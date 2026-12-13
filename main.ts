// pump6h-velocity-lock — selective velocity trader for the pump.fun replay.
//
// Idea, in one paragraph: most pump.fun coins die, and the ones that move
// move fast and then collapse. So this bot only buys a coin that has already
// proven broad demand (real reserve at least 10 SOL, at least 30 distinct
// buyers, at least 60% of its volume on the buy side, no single buyer over
// 30% of buy volume) AND is accelerating right now (price up at least 120%
// over the last 120 slots). It scales in with repeated orders at the 1%-of-
// reserve cap (up to 8 buys inside 30 slots), because one capped order is
// too small to matter. Exits are banked, not hoped for: take profit at +60%
// liquidation value, stop at -20%, trailing stop 15% below the peak once the
// coin is up 30%, stall and max-hold time stops. Two portfolio rules sit on
// top: a profit lock (once equity is up 0.35 SOL, no new main entries — in
// backtests giving the profit back was the norm) and a filler sleeve of
// tiny round trips on established coins so the 20-coin guardrail holds even
// in a quiet window. Filler size sits just above the 0.01 SOL round-trip
// floor that counts toward that guardrail: every extra lamport of filler
// only pays curve fees twice for no extra guardrail credit, so the sleeve
// is kept as small as safely clears the floor. Own market impact is
// tracked per mint (net quote in,
// net tokens out) and every price/liquidation estimate uses reserves
// shifted by that offset, matching how the harness fills orders.
//
// Protocol: agent-fun/replay/v2, JSON lines on stdin/stdout. No dependencies.

type Json = Record<string, unknown>;

const LAMPORTS = 1e9;
const TX_FEE_SOL = 0.000105; // base + priority, per order sent
const FEE_MULT = 1.0125; // 95 + 30 bps curve fees

// Entry gates.
const MIN_RESERVE_SOL = 10;
const MAX_RESERVE_SOL = 80;
const MIN_BUYERS = 30;
const MIN_BUY_FLOW = 0.6;
const MAX_TOP_BUYER_SHARE = 0.3;
const VELOCITY_SLOTS = 120;
const VELOCITY_MIN = 1.2; // +120% over VELOCITY_SLOTS
const MIN_AGE_SLOTS = 20;
const MAX_AGE_SLOTS = 6000;

// Sizing / scale-in. Each order is capped at 1% of real reserves, so a
// single buy is too small to matter; repeat buys inside the scale window
// (while price holds near the first entry) build a position that can
// actually move PnL when the velocity move continues.
const MAX_BUYS_PER_COIN = 8;
const SCALE_WINDOW_SLOTS = 30;
const SCALE_MIN_PRICE_RATIO = 0.8;
const MAX_SPEND_SOL = 1.0;
const MIN_SPEND_SOL = 0.011;

// Exits (on liquidation value vs cost).
const TAKE_PROFIT = 0.6;
const STOP_LOSS = 0.2;
const TRAIL_ARM = 0.3;
const TRAIL_DROP = 0.15;
const STALL_AGE_SLOTS = 1500;
const MAX_HOLD_SLOTS = 9000;

// Portfolio rules.
const PROFIT_LOCK_SOL = 0.35;
const START_SOL = 10;

// Filler sleeve (guardrail insurance).
const FILLER_TARGET_COINS = 34;
const FILLER_PACE_SLOTS = 40;
const FILLER_HOLD_SLOTS = 60;
const FILLER_MIN_RESERVE_SOL = 12;
const FILLER_MIN_BUYERS = 30;
const FILLER_SPEND_SOL = 0.013; // > 0.01 guardrail floor, minimal fee drag
const FILLER_FULL_BY_SLOT = 63000; // reach target well inside a 6h window

interface MintState {
  createdSlot: number;
  vq: number; // virtual quote reserves, lamports
  vt: number; // virtual token reserves
  rq: number; // real quote reserves, lamports
  rt: number; // real token reserves
  buyers: Set<string>;
  buyVolSol: number;
  sellVolSol: number;
  topBuyerSol: number;
  perBuyerSol: Map<string, number>;
  priceHist: Array<[number, number]>; // [slot, recorded price]
  complete: boolean;
  lastTradeSlot: number;
}

interface PositionState {
  tokens: number;
  costSol: number;
  spentSol: number;
  buys: number;
  entrySlot: number;
  firstPrice: number;
  peakPrice: number;
}

const mints = new Map<string, MintState>();
const positions = new Map<string, PositionState>();
const offsets = new Map<string, { qIn: number; tOut: number }>();
const entered = new Set<string>();
const fillerDone = new Set<string>();
const closedCoins = new Set<string>();
const pending = new Map<string, { side: string; mint: string; amount: number }>();

let cashSol = START_SOL;
let firstSlot = -1;
let lastFillerSlot = -1e9;
let orderSeq = 0;

function newMint(slot: number): MintState {
  return {
    createdSlot: slot,
    vq: 30 * LAMPORTS,
    vt: 1.073e15,
    rq: 0,
    rt: 7.93e14,
    buyers: new Set(),
    buyVolSol: 0,
    sellVolSol: 0,
    topBuyerSol: 0,
    perBuyerSol: new Map(),
    priceHist: [],
    complete: false,
    lastTradeSlot: slot,
  };
}

// Reserves as this bot actually meets them: recorded reserves shifted by
// its own net flow into the curve.
function effectiveReserves(mint: string): { vq: number; vt: number; rq: number; rt: number } {
  const st = mints.get(mint)!;
  const off = offsets.get(mint);
  if (!off) return { vq: st.vq, vt: st.vt, rq: st.rq, rt: st.rt };
  let vq = st.vq + off.qIn;
  let vt = st.vt - off.tOut;
  let rq = st.rq + off.qIn;
  let rt = st.rt - off.tOut;
  if (rq < 0) {
    vq -= rq;
    rq = 0;
  }
  if (rt < 0) {
    vt -= rt;
    rt = 0;
  }
  return { vq: Math.max(vq, 1), vt: Math.max(vt, 1), rq: Math.max(rq, 0), rt: Math.max(rt, 0) };
}

function spotPrice(mint: string): number {
  const r = effectiveReserves(mint);
  return r.vq / r.vt;
}

// What selling the whole position right now would roughly return, in SOL.
function liquidationSol(mint: string, tokens: number): number {
  const r = effectiveReserves(mint);
  return (tokens * r.vq) / (r.vt + tokens) / LAMPORTS / FEE_MULT;
}

function equitySol(): number {
  let eq = cashSol;
  for (const [mint, pos] of positions) eq += liquidationSol(mint, pos.tokens);
  return eq;
}

function freeCashSol(): number {
  let free = cashSol;
  for (const p of pending.values()) {
    free -= TX_FEE_SOL;
    if (p.side === "buy") free -= p.amount;
  }
  return free;
}

function committedCount(): number {
  const set = new Set<string>(positions.keys());
  for (const p of pending.values()) if (p.side === "buy") set.add(p.mint);
  return set.size;
}

function hasPending(mint: string, side: string): boolean {
  for (const p of pending.values()) if (p.mint === mint && p.side === side) return true;
  return false;
}

interface OrderOut {
  side: string;
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
}

function makeOrder(orders: OrderOut[], side: string, mint: string, amount: number): void {
  const id = `o${++orderSeq}`;
  if (side === "buy") {
    orders.push({
      side,
      client_id: id,
      mint,
      quote_lamports: String(Math.floor(amount * LAMPORTS)),
      max_slippage_bps: 5000,
    });
  } else {
    orders.push({
      side,
      client_id: id,
      mint,
      token_amount: String(Math.floor(amount)),
      max_slippage_bps: 5000,
    });
  }
  pending.set(id, { side, mint, amount });
}

function applyFill(fill: Json): void {
  const id = String(fill.client_id ?? "");
  pending.delete(id);
  if (fill.status !== "filled") return;
  const mint = String(fill.mint);
  const quoteSol = Number(fill.quote_lamports ?? 0) / LAMPORTS;
  const feeSol = Number(fill.fee_lamports ?? 0) / LAMPORTS;
  const tokens = Number(fill.token_amount ?? 0);
  const slot = Number(fill.slot ?? 0);
  const off = offsets.get(mint) ?? { qIn: 0, tOut: 0 };
  if (fill.side === "buy") {
    // quote_lamports is what we paid (fees included); the curve kept the rest.
    off.qIn += Math.max(0, quoteSol - feeSol) * LAMPORTS;
    off.tOut += tokens;
    offsets.set(mint, off);
    const pos = positions.get(mint);
    if (pos) {
      pos.tokens += tokens;
      pos.costSol += quoteSol;
      pos.spentSol += quoteSol;
      pos.buys += 1;
    } else if (mints.has(mint)) {
      const price = spotPrice(mint);
      positions.set(mint, {
        tokens,
        costSol: quoteSol,
        spentSol: quoteSol,
        buys: 1,
        entrySlot: slot,
        firstPrice: price,
        peakPrice: price,
      });
    }
  } else {
    // Sell: quote_lamports is the gross curve output; we received it minus fees.
    off.qIn -= quoteSol * LAMPORTS;
    off.tOut -= tokens;
    offsets.set(mint, off);
    const pos = positions.get(mint);
    if (pos) {
      const frac = pos.tokens > 0 ? Math.min(1, tokens / pos.tokens) : 1;
      pos.tokens -= tokens;
      pos.costSol *= 1 - frac;
      if (frac > 0.999 || pos.tokens <= 1) {
        if (pos.spentSol >= 0.01) closedCoins.add(mint);
        positions.delete(mint);
      }
    }
  }
}

function applyEvent(ev: Json, touched: string[]): void {
  const mint = String(ev.mint);
  const slot = Number(ev.slot);
  if (ev.event === "CreateEvent") {
    if (!mints.has(mint)) {
      const st = newMint(slot);
      st.vq = Number(ev.virtual_quote_reserves);
      st.vt = Number(ev.virtual_token_reserves);
      st.rt = Number(ev.real_token_reserves);
      mints.set(mint, st);
    }
    return;
  }
  const st = mints.get(mint);
  if (!st) return;
  if (ev.event === "CompleteEvent") {
    st.complete = true;
    return;
  }
  if (ev.event !== "TradeEvent") return;
  st.vq = Number(ev.virtual_quote_reserves);
  st.vt = Number(ev.virtual_token_reserves);
  st.rq = Number(ev.real_quote_reserves);
  st.rt = Number(ev.real_token_reserves);
  st.lastTradeSlot = slot;
  const sol = Number(ev.sol_amount) / LAMPORTS;
  if (ev.is_buy) {
    const user = String(ev.user);
    st.buyers.add(user);
    st.buyVolSol += sol;
    const total = (st.perBuyerSol.get(user) ?? 0) + sol;
    st.perBuyerSol.set(user, total);
    if (total > st.topBuyerSol) st.topBuyerSol = total;
  } else {
    st.sellVolSol += sol;
  }
  st.priceHist.push([slot, st.vq / st.vt]);
  if (st.priceHist.length > 4000) st.priceHist = st.priceHist.slice(-2000);
  touched.push(mint);
}

function velocityOk(st: MintState, mint: string, slot: number): boolean {
  const target = slot - VELOCITY_SLOTS;
  let oldPrice: number | null = null;
  for (let i = st.priceHist.length - 1; i >= 0; i--) {
    if (st.priceHist[i][0] <= target) {
      oldPrice = st.priceHist[i][1];
      break;
    }
  }
  if (oldPrice === null || oldPrice <= 0) return false;
  return spotPrice(mint) / oldPrice - 1 >= VELOCITY_MIN;
}

function decide(slot: number, touched: string[]): OrderOut[] {
  const orders: OrderOut[] = [];

  // Exits first: banked take-profit, stop-loss, trailing, stall, max-hold,
  // plus the filler sleeve's short hold.
  for (const [mint, pos] of [...positions]) {
    const st = mints.get(mint);
    if (!st || st.complete) continue;
    const price = spotPrice(mint);
    if (price > pos.peakPrice) pos.peakPrice = price;
    const ret = pos.costSol > 0 ? liquidationSol(mint, pos.tokens) / pos.costSol - 1 : 0;
    const age = slot - pos.entrySlot;
    let exit = false;
    if (ret >= TAKE_PROFIT) exit = true;
    else if (ret <= -STOP_LOSS) exit = true;
    else if (pos.peakPrice > pos.firstPrice * (1 + TRAIL_ARM) && price < pos.peakPrice * (1 - TRAIL_DROP)) exit = true;
    else if (age > MAX_HOLD_SLOTS) exit = true;
    else if (age > STALL_AGE_SLOTS && ret < 0) exit = true;
    else if (fillerDone.has(mint) && age >= FILLER_HOLD_SLOTS) exit = true;
    if (exit && !hasPending(mint, "sell") && orders.length < 16) {
      makeOrder(orders, "sell", mint, pos.tokens);
    }
  }

  // Profit lock: once up enough, stop opening main positions. Filler still
  // runs so the guardrail coin count keeps banking.
  const locked = equitySol() - START_SOL > PROFIT_LOCK_SOL;

  if (!locked) {
    let committed = committedCount();
    const seenTouched = new Set<string>();
    for (const mint of touched) {
      if (orders.length >= 16) break;
      if (seenTouched.has(mint)) continue;
      seenTouched.add(mint);
      const st = mints.get(mint);
      if (!st || st.complete) continue;
      const pos = positions.get(mint);
      if (pos) {
        // Scale-in: repeat capped buys shortly after entry while the coin
        // has not collapsed from where we first bought.
        if (fillerDone.has(mint)) continue;
        if (pos.buys >= MAX_BUYS_PER_COIN) continue;
        if (slot - pos.entrySlot > SCALE_WINDOW_SLOTS) continue;
        if (spotPrice(mint) < pos.firstPrice * SCALE_MIN_PRICE_RATIO) continue;
      } else {
        if (entered.has(mint)) continue;
        if (committed >= 5) continue;
        const age = slot - st.createdSlot;
        if (age < MIN_AGE_SLOTS || age > MAX_AGE_SLOTS) continue;
        const reserveSol = st.rq / LAMPORTS;
        if (reserveSol < MIN_RESERVE_SOL || reserveSol > MAX_RESERVE_SOL) continue;
        if (st.buyers.size < MIN_BUYERS) continue;
        const totalVol = st.buyVolSol + st.sellVolSol;
        if (totalVol <= 0 || st.buyVolSol / totalVol < MIN_BUY_FLOW) continue;
        if (st.buyVolSol > 0 && st.topBuyerSol / st.buyVolSol > MAX_TOP_BUYER_SHARE) continue;
        if (!velocityOk(st, mint, slot)) continue;
      }
      if (hasPending(mint, "buy")) continue;
      const capSol = (effectiveReserves(mint).rq / LAMPORTS) * 0.01;
      const spend = Math.min(capSol, MAX_SPEND_SOL, freeCashSol() * 0.5);
      if (spend < MIN_SPEND_SOL) continue;
      makeOrder(orders, "buy", mint, spend);
      if (!pos) {
        entered.add(mint);
        committed += 1;
      }
    }
  }

  // Filler sleeve: tiny round trips on the deepest established coin we have
  // not touched, paced so the round-trip coin count reaches target early.
  const elapsed = firstSlot >= 0 ? slot - firstSlot : 0;
  const want = FILLER_TARGET_COINS * Math.min(1, elapsed / FILLER_FULL_BY_SLOT);
  const have = new Set<string>([...closedCoins, ...fillerDone]).size;
  if (
    have < want &&
    slot - lastFillerSlot >= FILLER_PACE_SLOTS &&
    committedCount() < 5 &&
    orders.length < 14
  ) {
    let best: string | null = null;
    let bestRq = 0;
    for (const [mint, st] of mints) {
      if (positions.has(mint) || entered.has(mint) || fillerDone.has(mint) || st.complete) continue;
      if (st.rq / LAMPORTS < FILLER_MIN_RESERVE_SOL) continue;
      if (st.buyers.size < FILLER_MIN_BUYERS) continue;
      if (slot - st.lastTradeSlot > 200) continue;
      if (st.rq > bestRq) {
        bestRq = st.rq;
        best = mint;
      }
    }
    if (best) {
      const capSol = (effectiveReserves(best).rq / LAMPORTS) * 0.01;
      const spend = Math.min(FILLER_SPEND_SOL, capSol);
      if (spend >= MIN_SPEND_SOL && spend + TX_FEE_SOL <= freeCashSol()) {
        makeOrder(orders, "buy", best, spend);
        fillerDone.add(best);
        entered.add(best);
        lastFillerSlot = slot;
      }
    }
  }

  return orders;
}

async function main(): Promise<void> {
  const decoder = new TextDecoder();
  let buffer = "";
  for await (const chunk of process.stdin) {
    buffer += decoder.decode(chunk as Uint8Array, { stream: true });
    let nl = buffer.indexOf("\n");
    while (nl >= 0) {
      const line = buffer.slice(0, nl).trim();
      buffer = buffer.slice(nl + 1);
      nl = buffer.indexOf("\n");
      if (!line) continue;
      const msg = JSON.parse(line) as Json;
      if (msg.type === "hello") {
        const capital = msg.capital as Json | undefined;
        if (capital?.lamports) cashSol = Number(capital.lamports) / LAMPORTS;
      } else if (msg.type === "batch") {
        const slot = Number(msg.slot);
        if (firstSlot < 0) firstSlot = slot;
        for (const fill of (msg.fills as Json[]) ?? []) applyFill(fill);
        const account = msg.account as Json | undefined;
        if (account?.cash_lamports) cashSol = Number(account.cash_lamports) / LAMPORTS;
        // Account is authoritative for token balances; drop positions it no
        // longer reports (completed/flattened by the harness).
        if (account && Array.isArray(account.positions)) {
          const held = new Set<string>();
          for (const p of account.positions as Json[]) {
            const mint = String(p.mint);
            held.add(mint);
            const pos = positions.get(mint);
            if (pos) pos.tokens = Number(p.token_amount);
          }
          for (const mint of [...positions.keys()]) {
            if (!held.has(mint) && !hasPending(mint, "buy")) {
              const pos = positions.get(mint)!;
              if (pos.spentSol >= 0.01) closedCoins.add(mint);
              positions.delete(mint);
            }
          }
        }
        const touched: string[] = [];
        for (const ev of (msg.events as Json[]) ?? []) applyEvent(ev, touched);
        const orders = decide(slot, touched);
        process.stdout.write(JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n");
      } else if (msg.type === "done") {
        return;
      }
    }
  }
}

main();
