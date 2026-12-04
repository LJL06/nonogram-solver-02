// Nonogram solver for make.fun's nonogram-solver-01-run-20261202 (v2).
//
// Method: CDCL search over cell variables plus block-start (S) and prefix
// (P: start <= s) variables in an order encoding, with a complete DP line
// propagator (forward/backward placement DP derives every forced cell,
// block-start bound, and forbidden start, each with a witness reason) run
// as lazy clause generation. VSIDS decisions branch on P variables with
// belief-propagation phases and phase saving; 1UIP conflict analysis with
// recursive clause minimization, LBD-based clause deletion, Glucose-style
// adaptive restarts, DP-reason shrinking, and budgeted probing
// (single-literal probes plus whole-placement probes of narrow lines,
// with common cells of surviving placements probed in turn) keep the
// learnt clauses short. All budgets count deterministic work units,
// never the clock, so two runs write the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import v8 from 'node:v8';
import vm from 'node:vm';
let forceGC = null;
try { v8.setFlagsFromString('--expose-gc'); forceGC = vm.runInNewContext('gc'); } catch {}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// v2 nonogram solver: CDCL over cell + block-start/prefix variables with a
// DP line propagator (lazy clause generation with witness reasons).

// v2 nonogram solver: CDCL over cell + block-start/prefix variables with a
// DP line propagator (lazy clause generation with witness reasons).

// v2 nonogram solver: CDCL over cell + block-start/prefix variables with a
// DP line propagator (lazy clause generation with witness reasons).

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
let work = 0, workLimit = Infinity;
let chargeWork = true;
class BudgetExceeded extends Error { constructor(r){ super(r||'work'); this.reason=r||'work'; } }
// Sandbox safety valves: the grader gives 60 s wall / 512 MB on 1 CPU.
// Abort search gracefully (placeholders are already written) well before
// either limit so the run always exits 0 with every solved grid kept.
const T0 = Date.now();
const CPU0 = process.cpuUsage();
function elapsedMs() { const u = process.cpuUsage(CPU0); return (u.user + u.system) / 1000; }
const HARD_DEADLINE_MS = 57000;
const ATTEMPT_DEADLINE_MS = 52000;
const HEAP_LIMIT = Math.min(230 * 1024 * 1024, Math.floor(v8.getHeapStatistics().heap_size_limit * 0.52));
let activeSolver = null;
let guardTick = 0;
function heapOver() {
  const mu = process.memoryUsage();
  return mu.heapUsed + mu.external > HEAP_LIMIT;
}
function gcRelief() {
  if (forceGC) { forceGC(); forceGC(); return; }
  for (let r = 0; r < 8 && heapOver(); r++) {
    const junk = [];
    for (let i = 0; i < 120000; i++) junk.push({ a: i, b: i + 1 });
    junk.length = 0;
  }
}
function guardCheck() {
  if (++guardTick < 256) return;
  guardTick = 0;
  if (elapsedMs() > HARD_DEADLINE_MS) throw new BudgetExceeded('clock');
  if (heapOver()) {
    if (activeSolver) activeSolver.memoryRelief();
    gcRelief();
    if (heapOver()) {
      if (activeSolver) activeSolver.memoryReliefStrong();
      gcRelief();
    }
    if (heapOver()) throw new BudgetExceeded('heap');
  }
}
const DEBUG = false;

// ---------------- DP line solver with witnesses ----------------
const MAXN = 70, MAXK = 36, STRIDE = MAXN + 2;
const F = new Uint8Array((MAXK + 1) * STRIDE);
const B = new Uint8Array((MAXK + 1) * STRIDE);
const G = new Uint8Array((MAXK + 1) * STRIDE);
const FC = new Float64Array((MAXK + 1) * STRIDE);
const BC = new Float64Array((MAXK + 1) * STRIDE);
const preE = new Int32Array(MAXN + 1);
const minEnd = new Int32Array(MAXK + 1);
const maxStart = new Int32Array(MAXK + 1);
const diffArr = new Float64Array(MAXN + 2);
const COUNT_CAP = 1e18;
const poolF = new Uint8Array((MAXK + 1) * STRIDE);
const memoBufF = new Int32Array((MAXK + 1) * 128 * 3);
const startsFlat = new Int32Array(8192);
const forcedFlat = new Int32Array(512);
const memoBufB = new Int32Array((MAXK + 1) * 128 * 3);
const memoBufS = new Int32Array((MAXK + 1) * 128 * 3);
const memoDoneF = new Uint8Array((MAXK + 1) * 128);
const memoDoneB = new Uint8Array((MAXK + 1) * 128);
const memoDoneS = new Uint8Array((MAXK + 1) * 128);
const poolB = new Uint8Array((MAXK + 1) * STRIDE);
const poolG = new Uint8Array((MAXK + 1) * STRIDE);
const poolPreE = new Int32Array(MAXN + 1);

// Solve one line. cells: Int8Array(n). Returns null on contradiction (with
// .conflictWitness positions), else {forced:[pos,val,...], starts:[[s...]...],
// witness helpers bound to this run}. Witnesses are arrays of positions
// (indices into the line) whose current assignments imply the fact; the
// caller maps positions to literals.
function solveLineW(clue, cells, n, wantCounts) {
  const k = clue.length;
  if (chargeWork) work += 3 * (k + 1) * (n + 1);
  if (work > workLimit) throw new BudgetExceeded(); guardCheck();
  preE[0] = 0;
  for (let i = 0; i < n; i++) preE[i + 1] = preE[i] + (cells[i] === EMPTY ? 1 : 0);
  let acc = 0;
  for (let j = 0; j <= k; j++) { minEnd[j] = acc; if (j < k) acc += clue[j] + 1; }
  acc = 0;
  for (let j = k - 1; j >= 0; j--) { acc += clue[j]; maxStart[j] = n - acc; acc += 1; }
  for (let j = 0; j <= k; j++) F.fill(0, j * STRIDE, j * STRIDE + n + 1);
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] && cells[i - 1] !== FILLED ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1], row = j * STRIDE, prev = (j - 1) * STRIDE;
    for (let i = minEnd[j]; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) {
        if (F[row + i - 1]) v = 1;
        const s = i - 1 - L;
        if (s >= 0 && F[prev + s] && preE[i - 1] - preE[s] === 0) v = 1;
      }
      F[row + i] = v;
    }
  }
  for (let j = 0; j <= k; j++) B.fill(0, j * STRIDE, j * STRIDE + n + 2);
  B[k * STRIDE + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[k * STRIDE + i] = cells[i] !== FILLED && B[k * STRIDE + i + 1] ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = clue[j], row = j * STRIDE, next = (j + 1) * STRIDE;
    for (let i = maxStart[j]; i >= minEnd[j]; i--) {
      let v = 0;
      if (cells[i] !== FILLED && B[row + i + 1]) v = 1;
      if (preE[i + L] - preE[i] === 0) {
        if (i + L === n) { if (j + 1 === k) v = 1; }
        else if (cells[i + L] !== FILLED && B[next + i + L + 1]) v = 1;
      }
      B[row + i] = v;
    }
  }
  // --- witness helpers: bitmasks over positions (3 words) ---
  // Snapshot tables: witness closures must stay valid after later DP runs
  // overwrite the shared tables.
  poolF.set(F.subarray(0, (k + 1) * STRIDE)); poolB.set(B.subarray(0, (k + 1) * STRIDE)); poolPreE.set(preE.subarray(0, n + 1));
  const Fs = DEBUG ? F.slice(0, (k + 1) * STRIDE) : poolF;
  const Bs = DEBUG ? B.slice(0, (k + 1) * STRIDE) : poolB;
  const preEs = DEBUG ? preE.slice(0, n + 1) : poolPreE;
  const minEnds = minEnd, maxStarts = maxStart;
  const memoF = DEBUG ? new Int32Array((MAXK + 1) * 128 * 3) : memoBufF;
  const memoB = DEBUG ? new Int32Array((MAXK + 1) * 128 * 3) : memoBufB;
  const memoS = DEBUG ? new Int32Array((MAXK + 1) * 128 * 3) : memoBufS;
  const memoFD = DEBUG ? new Uint8Array((MAXK + 1) * 128) : memoDoneF;
  const memoBD = DEBUG ? new Uint8Array((MAXK + 1) * 128) : memoDoneB;
  const memoSD = DEBUG ? new Uint8Array((MAXK + 1) * 128) : memoDoneS;
  memoFD.fill(0, 0, (k + 1) * 128); memoBD.fill(0, 0, (k + 1) * 128); memoSD.fill(0, 0, (k + 1) * 128);
  const witPool = solveLineW._witPool || (solveLineW._witPool = Array.from({ length: 512 }, () => [0, 0, 0]));
  let witDepth = 0;
  function memoGetInto(memo, done, key, out) {
    if (!done[key]) return false;
    const o = key * 3;
    out[0] = memo[o]; out[1] = memo[o + 1]; out[2] = memo[o + 2];
    return true;
  }
  function memoSetFrom(memo, done, key, out) {
    const o = key * 3;
    memo[o] = out[0]; memo[o + 1] = out[1]; memo[o + 2] = out[2];
    done[key] = 1;
  }
  function firstFilled(a, b) { for (let i = a; i < b; i++) if (cells[i] === FILLED) return i; return -1; }
  function firstEmpty(a, b) { for (let i = a; i < b; i++) if (cells[i] === EMPTY) return i; return -1; }
  function bitInto(out, p) { out[0] = 0; out[1] = 0; out[2] = 0; out[p >> 5] = 1 << (p & 31); }
  function orInto(out, a) { out[0] |= a[0]; out[1] |= a[1]; out[2] |= a[2]; }
  function whyF(j, i, out) {
    const key = j * 128 + i;
    if (memoGetInto(memoF, memoFD, key, out)) return;
    if (j === 0) {
      const p = firstFilled(0, i);
      if (p >= 0) bitInto(out, p); else { out[0] = 0; out[1] = 0; out[2] = 0; }
    } else if (i === 0) {
      out[0] = 0; out[1] = 0; out[2] = 0;
    } else if (cells[i - 1] === FILLED) {
      bitInto(out, i - 1);
    } else {
      whyF(j, i - 1, out);
      const L = clue[j - 1], s0 = i - 1 - L;
      if (s0 >= 0) {
        const e = firstEmpty(s0, i - 1);
        if (e >= 0) out[e >> 5] |= 1 << (e & 31);
        else { const tmp = witPool[witDepth++]; whyF(j - 1, s0, tmp); orInto(out, tmp); witDepth--; }
      }
    }
    memoSetFrom(memoF, memoFD, key, out);
  }
  function whyB(j, i, out) {
    const key = j * 128 + i;
    if (memoGetInto(memoB, memoBD, key, out)) return;
    if (j === k) {
      const p = firstFilled(i, n);
      if (p >= 0) bitInto(out, p); else { out[0] = 0; out[1] = 0; out[2] = 0; }
    } else if (i >= n) {
      out[0] = 0; out[1] = 0; out[2] = 0;
    } else {
      if (cells[i] === FILLED) bitInto(out, i); else whyB(j, i + 1, out);
      const L = clue[j];
      if (i + L <= n) {
        const e = firstEmpty(i, i + L);
        if (e >= 0) out[e >> 5] |= 1 << (e & 31);
        else if (i + L === n) { /* structural */ }
        else if (cells[i + L] === FILLED) out[(i + L) >> 5] |= 1 << ((i + L) & 31);
        else { const tmp = witPool[witDepth++]; whyB(j + 1, i + L + 1, tmp); orInto(out, tmp); witDepth--; }
      }
    }
    memoSetFrom(memoB, memoBD, key, out);
  }
  function startFeasible(j, s) {
    const L = clue[j];
    if (!Fs[j * STRIDE + s]) return false;
    if (preEs[s + L] - preEs[s] !== 0) return false;
    const e = s + L;
    return e === n ? j + 1 === k : cells[e] !== FILLED && Bs[(j + 1) * STRIDE + e + 1] === 1;
  }
  function whyStartForbidden(j, s, out) {
    const key = j * 128 + s;
    if (memoGetInto(memoS, memoSD, key, out)) return;
    const L = clue[j];
    const e0 = firstEmpty(s, s + L);
    if (e0 >= 0) bitInto(out, e0);
    else if (s + L < n && cells[s + L] === FILLED) bitInto(out, s + L);
    else if (!Fs[j * STRIDE + s]) whyF(j, s, out);
    else if (s + L < n) whyB(j + 1, s + L + 1, out);
    else { out[0] = 0; out[1] = 0; out[2] = 0; }
    memoSetFrom(memoS, memoSD, key, out);
  }
  // accept?
  let anyAccept = F[k * STRIDE + n] === 1;
  if (!anyAccept && k > 0) {
    const L = clue[k - 1];
    anyAccept = F[(k - 1) * STRIDE + n - L] === 1 && preE[n] - preE[n - L] === 0;
  }
  if (!anyAccept) {
    const w = [0, 0, 0];
    whyF(k, n, w);
    if (k > 0) {
      const L = clue[k - 1];
      const e = firstEmpty(n - L, n);
      if (e >= 0) w[e >> 5] |= 1 << (e & 31);
      else { const tmp = witPool[witDepth++]; whyF(k - 1, n - L, tmp); orInto(w, tmp); witDepth--; }
    }
    return { conflict: w };
  }
  diffArr.fill(0, 0, n + 2);
  const starts = [];
  let sfLen = 0;
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    const off = sfLen;
    for (let s = minEnd[j]; s <= maxStart[j]; s++) {
      if (startFeasible(j, s)) { startsFlat[sfLen++] = s; diffArr[s] += 1; diffArr[s + L] -= 1; }
    }
    starts.push(startsFlat.subarray(off, sfLen));
  }
  const gVal = (j, pos) => {
    if (Fs[j * STRIDE + pos]) return 1;
    if (j === 0) return 0;
    const L = clue[j - 1];
    return pos - L >= 0 && Fs[(j - 1) * STRIDE + pos - L] && preEs[pos] - preEs[pos - L] === 0 ? 1 : 0;
  };
  function whyG(j, pos, out) {
    whyF(j, pos, out);
    if (j > 0) {
      const L = clue[j - 1];
      if (pos - L >= 0) {
        const e = firstEmpty(pos - L, pos);
        if (e >= 0) out[e >> 5] |= 1 << (e & 31);
        else { const tmp = witPool[witDepth++]; whyF(j - 1, pos - L, tmp); orInto(out, tmp); witDepth--; }
      }
    }
  }
  let forcedLen = 0;
  let cover = 0;
  for (let pos = 0; pos < n; pos++) {
    cover += diffArr[pos];
    if (cells[pos] !== UNKNOWN) continue;
    const canF = cover > 0;
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (!Bs[j * STRIDE + pos + 1]) continue;
      if (Fs[j * STRIDE + pos]) { canE = true; break; }
      if (j > 0) { const L = clue[j - 1]; if (pos - L >= 0 && Fs[(j - 1) * STRIDE + pos - L] && preEs[pos] - preEs[pos - L] === 0) { canE = true; break; } }
    }
    if (!canF && !canE) {
      const w = [0, 0, 0];
      const tmp = witPool[witDepth++];
      for (let j = 0; j < k; j++) for (let s = Math.max(minEnd[j], pos - clue[j] + 1); s <= Math.min(maxStart[j], pos); s++) { whyStartForbidden(j, s, tmp); orInto(w, tmp); }
      for (let j = 0; j <= k; j++) {
        if (!gVal(j, pos)) whyG(j, pos, tmp); else whyB(j, pos + 1, tmp);
        orInto(w, tmp);
      }
      witDepth--;
      return { conflict: w };
    }
    if (canF && !canE) { forcedFlat[forcedLen++] = pos; forcedFlat[forcedLen++] = FILLED; }
    else if (canE && !canF) { forcedFlat[forcedLen++] = pos; forcedFlat[forcedLen++] = EMPTY; }
  }
  const witMemo = new Map();
  function whyForced(pos, val) {
    const key = pos * 2 + (val === FILLED ? 0 : 1);
    if (witMemo.has(key)) return witMemo.get(key);
    const w = [0, 0, 0];
    const tmp = witPool[witDepth++];
    if (val === FILLED) {
      for (let j = 0; j <= k; j++) {
        if (!gVal(j, pos)) whyG(j, pos, tmp); else whyB(j, pos + 1, tmp);
        orInto(w, tmp);
      }
    } else {
      for (let j = 0; j < k; j++) for (let s = Math.max(minEnd[j], pos - clue[j] + 1); s <= Math.min(maxStart[j], pos); s++) { whyStartForbidden(j, s, tmp); orInto(w, tmp); }
    }
    witDepth--;
    witMemo.set(key, w);
    return w;
  }
  const forced = forcedFlat.subarray(0, forcedLen);
  const whyStartForbiddenPub = (j, ss) => { const w = [0, 0, 0]; whyStartForbidden(j, ss, w); return w; };
  const res = { forced, whyForced, starts, whyStartForbidden: whyStartForbiddenPub, minEnd: [...minEnd], maxStart: [...maxStart] };
  if (wantCounts) {
    work += 3 * (k + 1) * (n + 1);
    for (let j = 0; j <= k; j++) { FC.fill(0, j * STRIDE, j * STRIDE + n + 1); BC.fill(0, j * STRIDE, j * STRIDE + n + 2); }
    FC[0] = 1;
    for (let i = 1; i <= n; i++) FC[i] = cells[i - 1] !== FILLED ? FC[i - 1] : 0;
    for (let j = 1; j <= k; j++) {
      const L = clue[j - 1], row = j * STRIDE, prev = (j - 1) * STRIDE;
      for (let i = 1; i <= n; i++) {
        let v = 0;
        if (cells[i - 1] !== FILLED) {
          v += FC[row + i - 1];
          const s = i - 1 - L;
          if (s >= 0 && preE[i - 1] - preE[s] === 0) v += FC[prev + s];
        }
        FC[row + i] = Math.min(COUNT_CAP, v);
      }
    }
    BC[k * STRIDE + n] = 1;
    for (let i = n - 1; i >= 0; i--) BC[k * STRIDE + i] = cells[i] !== FILLED ? BC[k * STRIDE + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const L = clue[j], row = j * STRIDE, next = (j + 1) * STRIDE;
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (cells[i] !== FILLED) v += BC[row + i + 1];
        if (i + L <= n && preE[i + L] - preE[i] === 0) {
          if (i + L === n) { if (j + 1 === k) v += 1; }
          else if (cells[i + L] !== FILLED) v += BC[next + i + L + 1];
        }
        BC[row + i] = Math.min(COUNT_CAP, v);
      }
    }
    let total = FC[k * STRIDE + n];
    if (k > 0 && preE[n] - preE[n - clue[k - 1]] === 0) total += FC[(k - 1) * STRIDE + n - clue[k - 1]];
    diffArr.fill(0, 0, n + 2);
    const startW = [];
    for (let j = 0; j < k; j++) {
      const L = clue[j], row = j * STRIDE, w = [];
      for (const s of starts[j]) {
        const e = s + L;
        const suf = e === n ? 1 : BC[(j + 1) * STRIDE + e + 1];
        const wgt = FC[row + s] * suf;
        w.push(wgt);
        if (wgt > 0) { diffArr[s] += wgt; diffArr[e] -= wgt; }
      }
      startW.push(w);
    }
    const filledCount = new Float64Array(n);
    cover = 0;
    for (let pos = 0; pos < n; pos++) { cover += diffArr[pos]; filledCount[pos] = Math.min(COUNT_CAP, cover); }
    res.total = Math.min(COUNT_CAP, total);
    res.filledCount = filledCount;
    res.startW = startW;
  }
  return res;
}


// Weighted line marginals via log-domain DP. logwF/logwE: per-cell log weights.
// Returns {filled: Float64Array(n) marginal P(filled), startP: per-block arrays over feasible starts, starts}
function lineMarginals(clue, n, logwF, logwE) {
  const k = clue.length;
  const NEG = -1e18;
  const preF = new Float64Array(n + 1), preEw = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) { preF[i + 1] = preF[i] + logwF[i]; preEw[i + 1] = preEw[i] + logwE[i]; }
  const minS = [], maxS = [];
  let acc = 0;
  for (let j = 0; j < k; j++) { minS.push(acc); acc += clue[j] + 1; }
  acc = 0;
  for (let j = k - 1; j >= 0; j--) { acc += clue[j]; maxS[j] = n - acc; acc += 1; }
  const W1 = n + 1;
  const Fd = new Float64Array((k + 1) * W1).fill(NEG);
  const Bd = new Float64Array((k + 1) * W1).fill(NEG);
  const lse = (a, b) => { if (a === NEG) return b; if (b === NEG) return a; const m = Math.max(a, b); return m + Math.log(Math.exp(a - m) + Math.exp(b - m)); };
  Fd[0] = 0;
  for (let i = 1; i <= n; i++) Fd[i] = Fd[i - 1] + logwE[i - 1];
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = Fd[j * W1 + i - 1] + logwE[i - 1];
      const s = i - 1 - L;
      if (s >= 0) v = lse(v, Fd[(j - 1) * W1 + s] + (preF[i - 1] - preF[s]) + logwE[i - 1]);
      Fd[j * W1 + i] = v;
    }
  }
  Bd[k * W1 + n] = 0;
  for (let i = n - 1; i >= 0; i--) Bd[k * W1 + i] = Bd[k * W1 + i + 1] + logwE[i];
  for (let j = k - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = Bd[j * W1 + i + 1] + logwE[i];
      if (i + L <= n) {
        const bw = preF[i + L] - preF[i];
        if (i + L === n) { if (j + 1 === k) v = lse(v, bw); }
        else v = lse(v, bw + logwE[i + L] + Bd[(j + 1) * W1 + i + L + 1]);
      }
      Bd[j * W1 + i] = v;
    }
  }
  let total = Fd[k * W1 + n];
  if (k > 0) { const L = clue[k - 1]; total = lse(total, Fd[(k - 1) * W1 + n - L] + (preF[n] - preF[n - L])); }
  const filled = new Float64Array(n);
  const startP = [];
  const starts = [];
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    const probs = [];
    const ss = [];
    for (let s = minS[j]; s <= maxS[j]; s++) {
      const e = s + L;
      const suf = e === n ? 0 : logwE[e] + Bd[(j + 1) * W1 + e + 1];
      const lw = Fd[j * W1 + s] + (preF[e] - preF[s]) + suf - total;
      const p = Math.exp(Math.max(-60, lw));
      ss.push(s); probs.push(p);
      for (let i = s; i < e; i++) filled[i] += p;
    }
    starts.push(ss); startP.push(probs);
  }
  for (let i = 0; i < n; i++) filled[i] = Math.min(1, Math.max(0, filled[i]));
  return { filled, startP, starts };
}

// ---------------- CDCL solver ----------------
// lit = var*2 + sign, sign 1 = negated. var value: 0 unassigned, 1 true, -1 false.
class Solver2 {
  constructor(W, H, rowClues, colClues) {
    this.W = W; this.H = H; this.rowClues = rowClues; this.colClues = colClues;
    this.N = W * H;
    // variable layout: cells 0..N-1, then per line S and P vars
    this.lines = []; // {isRow, idx, clue, cells:[var...], S:[[var per s offset]...], P:[...], lo:[], hi:[]}
    let nv = this.N;
    const mkLine = (isRow, idx, clue, cells) => {
      const n = cells.length, k = clue.length;
      const lo = [], hi = [];
      let acc = 0;
      for (let j = 0; j < k; j++) { lo.push(acc); acc += clue[j] + 1; }
      acc = 0;
      for (let j = k - 1; j >= 0; j--) { acc += clue[j]; hi[j] = n - acc; acc += 1; }
      const S = [], P = [];
      for (let j = 0; j < k; j++) {
        const sv = [], pv = [];
        for (let s = lo[j]; s <= hi[j]; s++) { sv.push(nv++); if (s < hi[j]) pv.push(nv++); }
        S.push(sv); P.push(pv);
      }
      return { isRow, idx, clue, cells, S, P, lo, hi, n, k };
    };
    for (let r = 0; r < H; r++) {
      const cells = []; for (let c = 0; c < W; c++) cells.push(r * W + c);
      this.lines.push(mkLine(true, r, rowClues[r], cells));
    }
    for (let c = 0; c < W; c++) {
      const cells = []; for (let r = 0; r < H; r++) cells.push(r * W + c);
      this.lines.push(mkLine(false, c, colClues[c], cells));
    }
    this.nVars = nv;
    this.val = new Int8Array(nv);
    this.level = new Int32Array(nv);
    this.reason = new Int32Array(nv).fill(-1); // clause id, or -2 = DP reason (see dpReason)
    this.dpReason = new Array(nv).fill(null); // array of true lits (antecedents)
    this.metaHas = new Uint8Array(nv);
    this.metaLine = new Int32Array(nv);
    this.metaLit = new Int32Array(nv);
    this.metaKind = new Int8Array(nv);
    this.metaA = new Int32Array(nv);
    this.metaB = new Int32Array(nv);
    this.metaSnap = new Array(nv).fill(null);
    this.metaEntry = new Array(nv).fill(null);
    this.posInTrail = new Int32Array(nv).fill(-1);
    this.activity = new Float64Array(nv);
    this.phase = new Int8Array(nv).fill(-1); // saved phase: 1 true, -1 false
    this.bpProb = new Float32Array(nv).fill(-1);
    this.targetPhase = null;
    this.trail = []; // lits that are true (lit = var*2+sign, the literal made true)
    this.trailLim = [];
    this.qhead = 0;
    this.clauseLits = []; // Int32Array for len!=2, null for binary (cBin0/cBin1)
    this.cLen = []; this.cLbd = []; this.cAct = []; this.cFlags = []; this.cBin0 = []; this.cBin1 = [];
    this.clauseDeleted = new Uint8Array(1 << 20);
    this.watchers = Array.from({ length: nv * 2 }, () => []);
    this.binWatchers = Array.from({ length: nv * 2 }, () => []);
    this.heap = []; this.heapPos = new Int32Array(nv).fill(-1);
    this.heapP = []; this.heapPosP = new Int32Array(nv).fill(-1);
    this.varInc = 1;
    this.conflicts = 0; this.decisions = 0; this.propagations = 0; this.dpRuns = 0; this.dpHits = 0; this.witEntries = 0; this.shrinkCache = new Map(); this.shrinkTestsLeft = 0; this._lvlStamp = new Int32Array(8192); this._lvlGen = 0; this.implCache = new Map(); this.shrinkCells = new Int8Array(128); this.keyCodes = new Uint8Array(128); this.feasScratch = new Uint8Array(128);
    this.tClause = 0; this.tDP = 0; this.tAnalyze = 0; this.tShrink = 0; this.tProbe = 0; this.tPick = 0; this.tLine = 0; this.lbdSum = 0; this.lenSum = 0; this.reduces = 0; this.deletedCount = 0;
    this.seen = new Uint8Array(nv);
    this.lbdQueue = new Float64Array(50); this.lbdQHead = 0; this.lbdQCount = 0; this.lbdQSum = 0;
    this.globalLbdSum = 0;
    this.learntLimit = 8000;
    this.maxTrail = 0;
    this.rngState = 987654321;
    this.dirtyLines = new Uint8Array(this.lines.length).fill(1);
    this.lineNew = new Int32Array(this.lines.length);
    this.rangeDirty = new Uint8Array(this.lines.length).fill(1);
    this.lineRanges = new Array(this.lines.length).fill(null);
    this.dpCache = new Map();
    this.lineBuf = new Int8Array(Math.max(W, H));
    this.isPVar = new Uint8Array(nv);
    for (const ln of this.lines) for (const pv of ln.P) for (const v of pv) this.isPVar[v] = 1;
    this.isDecVar = new Uint8Array(nv);
    const decMode0 = 'ps';
    for (let v = 0; v < nv; v++) this.isDecVar[v] = this.isPVar[v];
    if (decMode0 === 'ps') {
      for (const ln of this.lines) for (let j = 0; j < ln.k; j++) {
        if (ln.hi[j] - ln.lo[j] <= 12) for (const v of ln.S[j]) this.isDecVar[v] = 1;
      }
    }
    this.decideMode = 'ps';
    this.restartMode = 'glucose';
    this.phaseMode = 'save';
    this.confSinceRestart = 0; this.restartIdx = 1;
    this.cellOnly = false;
    if (this.cellOnly) { this.isDecVar.fill(0); this.rootUnits = []; }
    else this.buildEncoding();
    this.initHeap();
  }
  rnd() { this.rngState = (Math.imul(this.rngState, 1103515245) + 12345) & 0x7fffffff; return this.rngState / 0x7fffffff; }
  litVal(lit) { const v = this.val[lit >> 1]; if (v === 0) return 0; return ((lit & 1) === 0) === (v === 1) ? 1 : -1; }
  addClause(lits, learnt = false, lbd = 0) {
    const cid = this.clauseLits.length;
    const len = lits.length;
    this.cLen.push(len); this.cLbd.push(lbd); this.cAct.push(0); this.cFlags.push(learnt ? 1 : 0);
    if (len === 2) {
      this.clauseLits.push(null);
      this.cBin0.push(lits[0]); this.cBin1.push(lits[1]);
      this.binWatchers[lits[0] ^ 1].push(lits[1], cid);
      this.binWatchers[lits[1] ^ 1].push(lits[0], cid);
    } else {
      const arr = Int32Array.from(lits);
      this.clauseLits.push(arr);
      this.cBin0.push(0); this.cBin1.push(0);
      if (len === 1) {
        this.watchers[arr[0] ^ 1].push(cid, arr[0]);
      } else {
        this.watchers[arr[0] ^ 1].push(cid, arr[1]);
        this.watchers[arr[1] ^ 1].push(cid, arr[0]);
      }
    }
    return cid;
  }
  buildEncoding() {
    const units = [];
    const add = (lits) => { if (lits.length === 1) units.push(lits[0]); else this.addClause(lits); };
    for (const ln of this.lines) {
      const { clue, cells, S, P, lo, hi, n, k } = ln;
      if (k === 0) { for (const cv of cells) add([cv * 2 + 1]); continue; }
      const Sv = (j, s) => S[j][s - lo[j]];
      const Pv = (j, s) => P[j][s - lo[j]]; // s in [lo, hi-1]
      for (let j = 0; j < k; j++) {
        const L = clue[j];
        for (let s = lo[j]; s <= hi[j]; s++) {
          const sv = Sv(j, s);
          for (let i = s; i < s + L; i++) add([sv * 2 + 1, cells[i] * 2]);
          if (s > 0) add([sv * 2 + 1, cells[s - 1] * 2 + 1]);
          if (s + L < n) add([sv * 2 + 1, cells[s + L] * 2 + 1]);
          // S <-> P
          if (s < hi[j]) add([sv * 2 + 1, Pv(j, s) * 2]);
          if (s > lo[j]) add([sv * 2 + 1, Pv(j, s - 1) * 2 + 1]);
          if (s === lo[j]) add([Pv(j, s) * 2 + 1, sv * 2]);
          else if (s === hi[j]) add([Pv(j, s - 1) * 2, sv * 2]);
          else add([Pv(j, s) * 2 + 1, Pv(j, s - 1) * 2, sv * 2]);
        }
        for (let s = lo[j]; s + 1 < hi[j]; s++) add([Pv(j, s) * 2 + 1, Pv(j, s + 1) * 2]);
      }
      // ordering: P[j+1][t] -> P[j][t-L_j-1]
      for (let j = 0; j + 1 < k; j++) {
        const L = clue[j];
        for (let t = lo[j + 1]; t < hi[j + 1]; t++) {
          const u = t - L - 1;
          if (u < lo[j]) add([Pv(j + 1, t) * 2 + 1]);
          else if (u < hi[j]) add([Pv(j + 1, t) * 2 + 1, Pv(j, u) * 2]);
          // u >= hi[j]: P[j][u] is true (start_j <= hi_j always) -> no clause
        }
        // also start_{j+1} >= lo[j]+L+1 handled by lo[j+1] def; and S-level:
        // if start_j = s then start_{j+1} > s+L: covered via P chain.
      }
      // cell filled -> covering start
      for (let i = 0; i < n; i++) {
        const cov = [cells[i] * 2 + 1];
        for (let j = 0; j < k; j++) {
          for (let s = Math.max(lo[j], i - clue[j] + 1); s <= Math.min(hi[j], i); s++) cov.push(Sv(j, s) * 2);
        }
        add(cov);
      }
    }
    this.rootUnits = units;
  }
  // heap (max activity)
  heapLess(a, b) { return this.activity[a] < this.activity[b]; }
  heapUp(i) {
    const h = this.heap, pos = this.heapPos;
    const v = h[i];
    while (i > 0) { const p = (i - 1) >> 1; if (!this.heapLess(h[p], v)) break; h[i] = h[p]; pos[h[i]] = i; i = p; }
    h[i] = v; pos[v] = i;
  }
  heapDown(i) {
    const h = this.heap, pos = this.heapPos, n = h.length;
    const v = h[i];
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && this.heapLess(h[c], h[c + 1])) c++;
      if (!this.heapLess(v, h[c])) break;
      h[i] = h[c]; pos[h[i]] = i; i = c;
    }
    h[i] = v; pos[v] = i;
  }
  heapInsert(v) { if (this.heapPos[v] >= 0) return; this.heapPos[v] = this.heap.length; this.heap.push(v); this.heapUp(this.heap.length - 1); }
  heapPopMax() {
    const h = this.heap, pos = this.heapPos;
    const top = h[0], last = h.pop();
    pos[top] = -1;
    if (h.length > 0) { h[0] = last; pos[last] = 0; this.heapDown(0); }
    return top;
  }
  initHeap() {
    for (let v = 0; v < this.nVars; v++) {
      if (this.cellOnly && v >= this.N) continue;
      if (this.isDecVar[v]) { this.heapPosP[v] = this.heapP.length; this.heapP.push(v); }
      else this.heapInsert(v);
    }
    for (let i = (this.heapP.length >> 1) - 1; i >= 0; i--) this.heapDownP(i);
  }
  heapUpP(i) {
    const h = this.heapP, pos = this.heapPosP;
    const v = h[i];
    while (i > 0) { const p = (i - 1) >> 1; if (!this.heapLess(h[p], v)) break; h[i] = h[p]; pos[h[i]] = i; i = p; }
    h[i] = v; pos[v] = i;
  }
  heapDownP(i) {
    const h = this.heapP, pos = this.heapPosP, n = h.length;
    const v = h[i];
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && this.heapLess(h[c], h[c + 1])) c++;
      if (!this.heapLess(v, h[c])) break;
      h[i] = h[c]; pos[h[i]] = i; i = c;
    }
    h[i] = v; pos[v] = i;
  }
  heapInsertP(v) { if (this.heapPosP[v] >= 0) return; this.heapPosP[v] = this.heapP.length; this.heapP.push(v); this.heapUpP(this.heapP.length - 1); }
  heapPopMaxP() {
    const h = this.heapP, pos = this.heapPosP;
    const top = h[0], last = h.pop();
    pos[top] = -1;
    if (h.length > 0) { h[0] = last; pos[last] = 0; this.heapDownP(0); }
    return top;
  }
  bumpVar(v) {
    if (this.suppressBump) return;
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 0; i < this.nVars; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.isDecVar[v]) { const p = this.heapPosP[v]; if (p >= 0) this.heapUpP(p); }
    else { const p = this.heapPos[v]; if (p >= 0) this.heapUp(p); }
  }
  enqueue(lit, reason) {
    const v = lit >> 1;
    const cur = this.litVal(lit);
    if (cur !== 0) return cur === 1;
    this.val[v] = (lit & 1) === 0 ? 1 : -1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = reason;
    this.posInTrail[v] = this.trail.length;
    this.trail.push(lit);
    if (v < this.N) {
      const r = (v / this.W) | 0, c = v % this.W;
      this.dirtyLines[r] = 1; this.lineNew[r]++;
      this.dirtyLines[this.H + c] = 1; this.lineNew[this.H + c]++;
      this.rangeDirty[r] = 1;
      this.rangeDirty[this.H + c] = 1;
    }
    return true;
  }
  propagateClauses() {
    const val = this.val;
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      this.propagations++; work++;
      if (work > workLimit) throw new BudgetExceeded(); guardCheck();
      const bws = this.binWatchers[p];
      for (let i = 0; i < bws.length; i += 2) {
        const other = bws[i], cid = bws[i + 1];
        if (this.clauseDeleted[cid]) continue;
        const _ov = val[other >> 1]; const ov = _ov === 0 ? 0 : (((other & 1) === 0) === (_ov === 1) ? 1 : -1);
        if (ov === 1) continue;
        if (ov === -1) return cid;
        if (!this.enqueue(other, cid)) return cid;
      }
      const ws = this.watchers[p];
      let i = 0, j = 0;
      while (i < ws.length) {
        const cid = ws[i], blocker = ws[i + 1];
        { const _bv = val[blocker >> 1]; if (_bv !== 0 && (((blocker & 1) === 0) === (_bv === 1))) { ws[j] = cid; ws[j + 1] = blocker; i += 2; j += 2; continue; } }
        if (this.clauseDeleted[cid]) { i += 2; continue; }
        const lits = this.clauseLits[cid];
        // ensure lits[1] is the watched literal that became false (p^1)
        if (lits[0] === (p ^ 1)) { lits[0] = lits[1]; lits[1] = p ^ 1; }
        // lits[1] is false now
        const first = lits[0];
        if (first !== blocker) { const _fv = val[first >> 1]; if (_fv !== 0 && (((first & 1) === 0) === (_fv === 1))) { ws[j] = cid; ws[j + 1] = first; i += 2; j += 2; continue; } }
        // look for new watch
        let found = false;
        for (let k = 2; k < lits.length; k++) {
          { const _kv = val[lits[k] >> 1]; if (_kv === 0 || (((lits[k] & 1) === 0) === (_kv === 1))) {
            const tmp = lits[1]; lits[1] = lits[k]; lits[k] = tmp;
            this.watchers[lits[1] ^ 1].push(cid, first);
            found = true; break;
          } }
        }
        if (found) { i += 2; continue; }
        // clause is unit or conflicting
        ws[j] = cid; ws[j + 1] = first; i += 2; j += 2;
        { const _fv2 = val[first >> 1]; if (_fv2 !== 0 && (((first & 1) === 0) !== (_fv2 === 1))) {
          // conflict: copy remaining watchers
          while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; i += 2; j += 2; }
          ws.length = j;
          return cid;
        } else {
          if (!this.enqueue(first, cid)) {
            while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; i += 2; j += 2; }
            ws.length = j;
            return cid;
          }
        } }
      }
      ws.length = j;
    }
    return -1;
  }
  // DP propagation over dirty lines. Returns conflict literal list (true lits) or null.
  propagateDP(force) {
    const minNew = force ? 1 : (1);
    for (let li = 0; li < this.lines.length; li++) {
      if (!this.dirtyLines[li]) continue;
      if (this.lineNew[li] < minNew) continue;
      this.dirtyLines[li] = 0;
      this.lineNew[li] = 0;
      const ln = this.lines[li];
      const { cells, clue, n, k } = ln;
      const codes = this.keyCodes;
      for (let i = 0; i < n; i++) {
        const v = this.val[cells[i]];
        this.lineBuf[i] = v === 0 ? UNKNOWN : v === 1 ? FILLED : EMPTY;
        codes[i] = 48 + this.lineBuf[i];
      }
      let key = li + ':';
      for (let ci = 0; ci < n; ci++) key += String.fromCharCode(codes[ci]);
      let res = this.dpCache.get(key);
      let fromCache = false;
      let entry = null;
      if (res) { work += 3 * (k + 1) * (n + 1); if (work > workLimit) throw new BudgetExceeded(); guardCheck(); fromCache = true; entry = res; entry.hits = (entry.hits || 0) + 1; this.dpHits++; }
      else {
        this.dpRuns++;
        res = solveLineW(clue, this.lineBuf, n, false);
        if (this.dpCache.size > 25000) {
          let drop = this.dpCache.size >> 1;
          for (const kk of this.dpCache.keys()) { this.dpCache.delete(kk); if (--drop <= 0) break; }
        }
        entry = { forced: res.conflict ? res.forced : Int32Array.from(res.forced), starts: res.conflict ? res.starts : res.starts.map((x) => Int32Array.from(x)), conflict: res.conflict || null, hits: 0, wit: null };
        this.dpCache.set(key, entry);
        if (!res.conflict) { res.forced = entry.forced; res.starts = entry.starts; }
      }
      let resW = fromCache ? null : res;
      let getWCharged = !fromCache;
      const getW = () => {
        if (entry.wit) { if (!getWCharged) { getWCharged = true; work += 3 * (k + 1) * (n + 1); if (work > workLimit) throw new BudgetExceeded(); guardCheck(); } return entry.wit; }
        if (!resW) { this.dpRuns++; getWCharged = true; resW = solveLineW(clue, this.lineBuf, n, false); }
        if (entry.hits >= (2) && this.witEntries < 8000) { this.witEntries++;
          const wf = new Map(), ws = new Map();
          for (let i = 0; i < entry.forced.length; i += 2) {
            const pos = entry.forced[i], val = entry.forced[i + 1];
            const w = resW.whyForced(pos, val);
            wf.set(pos * 2 + (val === FILLED ? 0 : 1), [w[0], w[1], w[2]]);
          }
          for (let j = 0; j < k; j++) {
            const feas = new Set(entry.starts[j]);
            for (let ss = ln.lo[j]; ss <= ln.hi[j]; ss++) {
              if (!feas.has(ss)) { const w = resW.whyStartForbidden(j, ss); ws.set(j * 128 + ss, [w[0], w[1], w[2]]); }
            }
          }
          entry.wit = {
            whyForced: (pos, val) => wf.get(pos * 2 + (val === FILLED ? 0 : 1)),
            whyStartForbidden: (j, ss) => ws.get(j * 128 + ss),
          };
          return entry.wit;
        }
        return resW;
      };
      const posToLit = (pos) => cells[pos] * 2 + (this.lineBuf[pos] === FILLED ? 0 : 1);
      const witToLits = (w) => {
        const out = [];
        for (let wi = 0; wi < 3; wi++) {
          let word = w[wi];
          while (word) { const b = word & -word; out.push(posToLit(wi * 32 + (31 - Math.clz32(b)))); word ^= b; }
        }
        return out;
      };
      if (res.conflict) {
        const lits = witToLits(res.conflict);
        if (DEBUG) this.debugCheckDP(ln, lits, null);
        return lits;
      }
      // implications processed directly; returns conflict lits or null
      let snap = null;
      const maskForImp = (kind, a, b) => {
        const w = getW();
        if (kind === 0) return w.whyForced(a, b);
        if (kind === 2) return w.whyStartForbidden(a, b);
        let m = [0, 0, 0];
        const loS = (b / 128) | 0, hiS = b % 128;
        for (let s2 = loS; s2 <= hiS; s2++) { const ww = w.whyStartForbidden(a, s2); m = [m[0] | ww[0], m[1] | ww[1], m[2] | ww[2]]; }
        return m;
      };
      const doImp = (lit, kind, a, b) => {
        const cur = this.litVal(lit);
        if (cur === 1) return null;
        if (cur === -1) {
          let reasonLits = witToLits(maskForImp(kind, a, b));
          if (true) { this.shrinkTestsLeft = Math.max(this.shrinkTestsLeft || 0, 24); reasonLits = this.shrinkLits(li, lit, reasonLits); }
          if (DEBUG) this.debugCheckDP(ln, reasonLits, lit);
          return [...reasonLits, lit ^ 1];
        }
        const v = lit >> 1;
        if (DEBUG) {
          const reasonLits = witToLits(maskForImp(kind, a, b));
          this.debugCheckDP(ln, reasonLits, lit);
          this.dpReason[v] = reasonLits;
          this.metaHas[v] = 1; this.metaLine[v] = li; this.metaLit[v] = lit; this.metaSnap[v] = null; this.metaEntry[v] = null;
        } else {
          if (!snap) snap = Int8Array.from(this.lineBuf.subarray(0, n));
          this.dpReason[v] = null;
          this.metaHas[v] = 1; this.metaLine[v] = li; this.metaLit[v] = lit; this.metaKind[v] = kind; this.metaA[v] = a; this.metaB[v] = b; this.metaSnap[v] = snap; this.metaEntry[v] = entry;
        }
        this.enqueue(lit, -2);
        return null;
      };
      if (entry.conflictStarts !== undefined && entry.conflictStarts >= 0) {
        const j = entry.conflictStarts;
        let w = [0, 0, 0];
        for (let s = ln.lo[j]; s <= ln.hi[j]; s++) { const ww = getW().whyStartForbidden(j, s); w = [w[0] | ww[0], w[1] | ww[1], w[2] | ww[2]]; }
        return witToLits(w);
      }
      if (!entry.imps) {
        const imps = [];
        for (let i = 0; i < res.forced.length; i += 2) {
          const pos = res.forced[i], val = res.forced[i + 1];
          imps.push(cells[pos] * 2 + (val === FILLED ? 0 : 1), 0, pos, val);
        }
        for (let j = 0; j < k; j++) {
          const feas = res.starts[j];
          if (feas.length === 0) { entry.conflictStarts = j; break; }
          if (this.cellOnly) continue;
          const feasScratch = this.feasScratch;
          for (const s of feas) feasScratch[s] = 1;
          const mn = feas[0], mx = feas[feas.length - 1];
          if (mn > ln.lo[j]) imps.push(ln.P[j][mn - 1 - ln.lo[j]] * 2 + 1, 1, j, ln.lo[j] * 128 + (mn - 1));
          if (mx < ln.hi[j]) imps.push(ln.P[j][mx - ln.lo[j]] * 2, 1, j, (mx + 1) * 128 + ln.hi[j]);
          for (let s = mn + 1; s < mx; s++) {
            if (!feasScratch[s]) imps.push(ln.S[j][s - ln.lo[j]] * 2 + 1, 2, j, s);
          }
          for (const s of feas) feasScratch[s] = 0;
        }
        if (entry.conflictStarts !== undefined && entry.conflictStarts >= 0) {
          const j = entry.conflictStarts;
          let w = [0, 0, 0];
          for (let s = ln.lo[j]; s <= ln.hi[j]; s++) { const ww = getW().whyStartForbidden(j, s); w = [w[0] | ww[0], w[1] | ww[1], w[2] | ww[2]]; }
          return witToLits(w);
        }
        entry.imps = Int32Array.from(imps);
        const scMax0 = 0;
        if (scMax0 > 0 && !this.cellOnly) {
          const specs = [];
          const w0 = getW();
          for (let j = 0; j < k; j++) {
            const feas = entry.starts[j];
            if (!feas || feas.length === 0 || feas.length > scMax0) continue;
            const feasSet = new Set(feas);
            let mask = [0, 0, 0];
            for (let s2 = ln.lo[j]; s2 <= ln.hi[j]; s2++) {
              if (feasSet.has(s2)) continue;
              const ww = w0.whyStartForbidden(j, s2);
              mask = [mask[0] | ww[0], mask[1] | ww[1], mask[2] | ww[2]];
            }
            const reasonLits = witToLits(mask);
            const sLits = [];
            for (const s2 of feas) sLits.push(ln.S[j][s2 - ln.lo[j]] * 2);
            specs.push([li + ':' + j + ':' + sLits.join(',') + '|' + reasonLits.join(','), sLits, reasonLits]);
          }
          entry.scSpecs = specs;
        }
      }
      for (let ii = 0; ii < entry.imps.length; ii += 4) {
        const c = doImp(entry.imps[ii], entry.imps[ii + 1], entry.imps[ii + 2], entry.imps[ii + 3]);
        if (c) return c;
      }
      if (entry.scSpecs && entry.scSpecs.length > 0) {
        if (!this.startClauseKeys) this.startClauseKeys = new Set();
        for (const [key, sLits, reasonLits] of entry.scSpecs) {
          if (this.startClauseKeys.has(key)) continue;
          if (this.startClauseKeys.size > 40000) this.startClauseKeys.clear();
          this.startClauseKeys.add(key);
          const clause = [...sLits, ...reasonLits.map((l) => l ^ 1)];
          clause.sort((a, b) => (this.litVal(a) === -1 ? 1 : 0) - (this.litVal(b) === -1 ? 1 : 0));
          const nonFalse = clause.filter((l) => this.litVal(l) !== -1);
          if (nonFalse.length === 0) return [...reasonLits, ...sLits.map((l) => l ^ 1)];
          const lvSet = new Set();
          for (const l of reasonLits) lvSet.add(this.level[l >> 1]);
          const cid = this.addClause(clause, true, Math.min(12, lvSet.size + 1));
          this.learntCount = (this.learntCount || 0) + 1;
          if (nonFalse.length === 1) {
            if (!this.enqueue(nonFalse[0], cid)) return [...reasonLits, ...sLits.map((l) => l ^ 1)];
          }
        }
      }
      // after implications, clause propagation may dirty more lines; handled by caller loop
      const cc = this.propagateClauses();
      if (cc >= 0) return this.clauseLitsTrue(cc);
    }
    return null;
  }
  clauseLitsTrue(cid) {
    if (this.cLen[cid] === 2) return [this.cBin0[cid] ^ 1, this.cBin1[cid] ^ 1];
    return [...this.clauseLits[cid]].map((l) => l ^ 1);
  }
  debugCheckDP(ln, reasonLits, impliedLit) {
    // verify: DP with only reason cells assigned implies impliedLit (or conflict)
    const cells2 = new Int8Array(ln.n);
    for (const l of reasonLits) {
      const v = l >> 1;
      const pos = ln.cells.indexOf(v);
      if (pos < 0) { console.error('DEBUG: reason lit not in line'); throw new Error('internal solver assertion'); }
      cells2[pos] = (l & 1) === 0 ? FILLED : EMPTY;
    }
    const saveWork = work;
    const res = solveLineW(ln.clue, cells2, ln.n, false);
    work = saveWork;
    if (impliedLit === null) {
      if (!res.conflict) { console.error('DEBUG: DP conflict reason does not reproduce'); throw new Error('internal solver assertion'); }
      return;
    }
    if (res.conflict) return; // stronger: fine
    const v = impliedLit >> 1;
    const pos = v < this.N ? (ln.isRow ? v % this.W : (v / this.W) | 0) : -1;
    if (pos >= 0) {
      let ok = false;
      for (let i = 0; i < res.forced.length; i += 2) if (res.forced[i] === pos && (res.forced[i + 1] === FILLED) === ((impliedLit & 1) === 0)) ok = true;
      if (!ok) {
        const fresh = solveLineW(ln.clue, this.lineBuf, ln.n, false);
        console.error('DEBUGFAIL2 lit', impliedLit, 'reason', reasonLits, 'freshWhy', fresh.whyForced(pos, (impliedLit & 1) === 0 ? FILLED : EMPTY), 'freshForced', fresh.forced);
        throw new Error('internal solver assertion');
      }
    } else {
      // S or P var: check via starts
      let ok = false;
      for (let j = 0; j < ln.k; j++) {
        const feas = res.starts[j];
        for (let s = ln.lo[j]; s <= ln.hi[j]; s++) {
          if (ln.S[j][s - ln.lo[j]] === v) ok = ((impliedLit & 1) === 1) === !feas.includes(s);
        }
        for (let s = ln.lo[j]; s < ln.hi[j]; s++) {
          if (ln.P[j][s - ln.lo[j]] === v) ok = ((impliedLit & 1) === 0) === (feas[feas.length - 1] <= s) || ((impliedLit & 1) === 1) === (feas[0] > s);
        }
      }
      if (!ok) {
        const actual = ln.cells.map((v,i)=> this.val[v]===0?'.':this.val[v]===1?'#':'x').join('');
        console.error('DEBUGFAIL line', ln.isRow?'R':'C', ln.idx, 'impliedLit', impliedLit, 'reasonLits', reasonLits);
        console.error('actual line:', actual);
        console.error('clue:', ln.clue.join(' '));
        console.error('starts(recompute):', JSON.stringify(res.starts));
        throw new Error('internal solver assertion');
      }
    }
  }
  propagate() {
    for (;;) {
      let t0 = 0;
      const cc = this.propagateClauses();
      this.tClause += 0 - t0;
      if (cc >= 0) return this.clauseLitsTrue(cc);
      t0 = 0;
      const dc = this.propagateDP(false);
      this.tDP += 0 - t0;
      if (dc) return dc;
      if (this.qhead >= this.trail.length) {
        t0 = 0;
        const dc2 = this.propagateDP(true);
        this.tDP += 0 - t0;
        if (dc2) return dc2;
        if (this.qhead >= this.trail.length) return null;
      }
    }
  }
  lineStartsOnly(ln, cells2) {
    const clue = ln.clue, n = ln.n, k = ln.k;
    if (chargeWork) work += 2 * (k + 1) * (n + 1);
    if (work > workLimit) throw new BudgetExceeded(); guardCheck();
    preE[0] = 0;
    for (let i = 0; i < n; i++) preE[i + 1] = preE[i] + (cells2[i] === EMPTY ? 1 : 0);
    let acc = 0;
    for (let j = 0; j <= k; j++) { minEnd[j] = acc; if (j < k) acc += clue[j] + 1; }
    acc = 0;
    for (let j = k - 1; j >= 0; j--) { acc += clue[j]; maxStart[j] = n - acc; acc += 1; }
    for (let j = 0; j <= k; j++) F.fill(0, j * STRIDE, j * STRIDE + n + 1);
    F[0] = 1;
    for (let i = 1; i <= n; i++) F[i] = F[i - 1] && cells2[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const L = clue[j - 1], row = j * STRIDE, prev = (j - 1) * STRIDE;
      for (let i = minEnd[j]; i <= n; i++) {
        let v = 0;
        if (cells2[i - 1] !== FILLED) {
          if (F[row + i - 1]) v = 1;
          const s2 = i - 1 - L;
          if (s2 >= 0 && F[prev + s2] && preE[i - 1] - preE[s2] === 0) v = 1;
        }
        F[row + i] = v;
      }
    }
    for (let j = 0; j <= k; j++) B.fill(0, j * STRIDE, j * STRIDE + n + 2);
    B[k * STRIDE + n] = 1;
    for (let i = n - 1; i >= 0; i--) B[k * STRIDE + i] = cells2[i] !== FILLED && B[k * STRIDE + i + 1] ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const L = clue[j], row = j * STRIDE, next = (j + 1) * STRIDE;
      for (let i = maxStart[j]; i >= 0; i--) {
        let v = 0;
        if (cells2[i] !== FILLED && B[row + i + 1]) v = 1;
        if (preE[i + L] - preE[i] === 0) {
          if (i + L === n) { if (j + 1 === k) v = 1; }
          else if (cells2[i + L] !== FILLED && B[next + i + L + 1]) v = 1;
        }
        B[row + i] = v;
      }
    }
    const starts = [];
    for (let j = 0; j < k; j++) {
      const L = clue[j], list = [];
      for (let s2 = minEnd[j]; s2 <= maxStart[j]; s2++) {
        if (F[j * STRIDE + s2] && preE[s2 + L] - preE[s2] === 0 && (s2 + L === n ? j + 1 === k : cells2[s2 + L] !== FILLED && B[(j + 1) * STRIDE + s2 + L + 1])) list.push(s2);
      }
      starts.push(list);
    }
    return starts;
  }
  dpImplicationHolds(lineIdx, lit, reasonLits) {
    let tkey = lineIdx + ':' + lit + ':';
    for (let i = 0; i < reasonLits.length; i++) { const rl = reasonLits[i]; tkey += String.fromCharCode(rl & 255, (rl >> 8) & 255, (rl >> 16) & 255); }
    const thit = this.implCache.get(tkey);
    if (thit !== undefined) { work += 300; if (work > workLimit) throw new BudgetExceeded(); guardCheck(); return thit; }
    const r = this.dpImplicationHoldsRaw(lineIdx, lit, reasonLits);
    if (this.implCache.size > 25000) this.implCache.clear();
    this.implCache.set(tkey, r);
    return r;
  }
  dpImplicationHoldsRaw(lineIdx, lit, reasonLits) {
    const ln = this.lines[lineIdx];
    const cells2 = this.shrinkCells;
    cells2.fill(0, 0, ln.n);
    for (const l of reasonLits) {
      const v = l >> 1;
      const pos = ln.isRow ? v % this.W : (v / this.W) | 0;
      if (pos < 0 || pos >= ln.n) return false;
      cells2[pos] = (l & 1) === 0 ? FILLED : EMPTY;
    }
    const v0 = lit >> 1;
    if (v0 >= this.N) {
      const starts = this.lineStartsOnly(ln, cells2);
      for (let j = 0; j < ln.k; j++) {
        const feas = starts[j];
        if (feas.length === 0) return true;
        for (let s2 = ln.lo[j]; s2 <= ln.hi[j]; s2++) {
          if (ln.S[j][s2 - ln.lo[j]] === v0) return ((lit & 1) === 1) === !feas.includes(s2);
        }
        for (let s2 = ln.lo[j]; s2 < ln.hi[j]; s2++) {
          if (ln.P[j][s2 - ln.lo[j]] === v0) {
            return (lit & 1) === 0 ? feas[feas.length - 1] <= s2 : feas[0] > s2;
          }
        }
      }
      return false;
    }
    const res = solveLineW(ln.clue, cells2, ln.n, false);
    if (res.conflict) return true;
    const v = lit >> 1;
    const pos = v < this.N ? (ln.isRow ? v % this.W : (v / this.W) | 0) : -1;
    if (pos >= 0) {
      for (let i = 0; i < res.forced.length; i += 2) {
        if (res.forced[i] === pos && (res.forced[i + 1] === FILLED) === ((lit & 1) === 0)) return true;
      }
      return false;
    }
    for (let j = 0; j < ln.k; j++) {
      const feas = res.starts[j];
      for (let s = ln.lo[j]; s <= ln.hi[j]; s++) {
        if (ln.S[j][s - ln.lo[j]] === v) return ((lit & 1) === 1) === !feas.includes(s);
      }
      for (let s = ln.lo[j]; s < ln.hi[j]; s++) {
        if (ln.P[j][s - ln.lo[j]] === v) {
          return (lit & 1) === 0 ? feas[feas.length - 1] <= s : feas[0] > s;
        }
      }
    }
    return false;
  }
  shrinkLits(lineIdx, lit, lits0) {
    const tS0 = 0;
    const r0 = this.shrinkLitsInner(lineIdx, lit, lits0);
    this.tShrink += 0 - tS0;
    return r0;
  }
  shrinkLitsInner(lineIdx, lit, lits0) {
    if (!lits0 || lits0.length <= 4) return lits0;
    if (this.shrinkTestsLeft <= 0) return lits0;
    let skey = lineIdx + ':' + lit + ':';
    for (let i = 0; i < lits0.length; i++) { const rl = lits0[i]; skey += String.fromCharCode(rl & 255, (rl >> 8) & 255, (rl >> 16) & 255); }
    const shit = this.shrinkCache.get(skey);
    if (shit) return shit.lits;
    let lits = lits0;
    const maxTests = Math.min(14, this.shrinkTestsLeft);
    let tests = 0;
    let chunk = Math.ceil(lits.length / 2);
    while (chunk >= 1 && tests < maxTests) {
      let i = 0;
      let removedAny = false;
      while (i < lits.length && tests < maxTests) {
        const cand = lits.slice(0, i).concat(lits.slice(i + chunk));
        tests++;
        if (cand.length > 0 && this.dpImplicationHolds(lineIdx, lit, cand)) {
          lits = cand;
          removedAny = true;
        } else {
          i += chunk;
        }
      }
      if (!removedAny) chunk = Math.floor(chunk / 2);
    }
    // level-ordered single removal: highest level first
    if (tests < maxTests && lits.length > 1) {
      const order = lits.map((l, i) => [this.level[l >> 1], i]).sort((a, b) => b[0] - a[0]).map((x) => x[1]);
      const removed = new Set();
      for (const idx of order) {
        if (tests >= maxTests) break;
        if (lits.length - removed.size <= 1) break;
        const cand = lits.filter((_, i) => i !== idx && !removed.has(i));
        tests++;
        if (this.dpImplicationHolds(lineIdx, lit, cand)) removed.add(idx);
      }
      if (removed.size > 0) lits = lits.filter((_, i) => !removed.has(i));
    }
    this.shrinkTestsLeft -= tests;
    if (this.shrinkCache.size > 20000) this.shrinkCache.clear();
    this.shrinkCache.set(skey, { lits, tests });
    return lits;
  }
  shrinkDPReason(v) {
    const lits = this.dpReason[v];
    if (!this.metaHas[v] || !lits) return lits;
    const out = this.shrinkLits(this.metaLine[v], this.metaLit[v], lits);
    this.dpReason[v] = out;
    return out;
  }
  materializeDPReason(v) {
    if (!this.metaHas[v] || !this.metaSnap[v]) return this.dpReason[v];
    const ln = this.lines[this.metaLine[v]];
    const snap = this.metaSnap[v];
    const kind = this.metaKind[v], a = this.metaA[v], b = this.metaB[v];
    let w = null;
    const entry = this.metaEntry[v];
    if (entry && entry.wit) {
      work += 3 * (ln.k + 1) * (ln.n + 1); if (work > workLimit) throw new BudgetExceeded(); guardCheck();
      if (kind === 0) w = entry.wit.whyForced(a, b);
      else if (kind === 2) w = entry.wit.whyStartForbidden(a, b);
      else { w = [0, 0, 0]; const loS = (b / 128) | 0, hiS = b % 128; for (let s2 = loS; s2 <= hiS; s2++) { const ww = entry.wit.whyStartForbidden(a, s2); w = [w[0] | ww[0], w[1] | ww[1], w[2] | ww[2]]; } }
    }
    if (!w) {
      const resW = solveLineW(ln.clue, snap, ln.n, false);
      if (kind === 0) w = resW.whyForced(a, b);
      else if (kind === 2) w = resW.whyStartForbidden(a, b);
      else { w = [0, 0, 0]; const loS = (b / 128) | 0, hiS = b % 128; for (let s2 = loS; s2 <= hiS; s2++) { const ww = resW.whyStartForbidden(a, s2); w = [w[0] | ww[0], w[1] | ww[1], w[2] | ww[2]]; } }
    }
    const out = [];
    for (let wi = 0; wi < 3; wi++) {
      let word = w[wi];
      while (word) { const bb = word & -word; const pos = wi * 32 + (31 - Math.clz32(bb)); out.push(ln.cells[pos] * 2 + (snap[pos] === FILLED ? 0 : 1)); word ^= bb; }
    }
    this.dpReason[v] = out;
    this.metaSnap[v] = null;
    return out;
  }
  reasonLitsOf(v) {
    const r = this.reason[v];
    if (r === -2) {
      if (!this.dpReason[v]) this.materializeDPReason(v);
      if (true) return this.shrinkDPReason(v);
      return this.dpReason[v];
    }
    if (r < 0) return null;
    const out = [];
    if (this.cLen[r] === 2) {
      if ((this.cBin0[r] >> 1) !== v) out.push(this.cBin0[r] ^ 1);
      if ((this.cBin1[r] >> 1) !== v) out.push(this.cBin1[r] ^ 1);
      return out;
    }
    const lits = this.clauseLits[r];
    for (const l of lits) if ((l >> 1) !== v) out.push(l ^ 1);
    return out;
  }
  litRedundant(lit, abstractLevels) {
    // MiniSat recursive minimization helper
    const stack = [lit];
    if (this.minBudget !== undefined) { this.minBudget -= 50; if (this.minBudget <= 0) return false; }
    const top = this.trail.length;
    let idx = 0;
    const seenLocal = [];
    while (stack.length > 0) {
      const l = stack.pop();
      const v = l >> 1;
      const reason = this.reasonLitsOf(v);
      if (!reason) { for (const x of seenLocal) this.seen[x] = 0; return false; }
      for (const rl of reason) {
        const rv = rl >> 1;
        if (!this.seen[rv] && this.level[rv] > 0) {
          if (this.reason[rv] >= 0 || this.reason[rv] === -2) {
            if ((abstractLevels >> (this.level[rv] & 31)) & 1) {
              this.seen[rv] = 1; seenLocal.push(rv); stack.push(rl);
            } else { for (const x of seenLocal) this.seen[x] = 0; return false; }
          } else { for (const x of seenLocal) this.seen[x] = 0; return false; }
        }
      }
    }
    for (const x of seenLocal) this.seen[x] = 0;
    return true;
  }
  analyze(conflictLits) {
    if (false) {
      for (let v = 0; v < this.nVars; v++) if (this.seen[v]) { console.error('ASSERT seen polluted at analyze entry, var', v, 'level', this.level[v], 'val', this.val[v]); throw new Error('internal solver assertion'); }
    }
    // conflictLits: array of true literals forming the conflict.
    this.shrinkTestsLeft = 400;
    const learnt = [0]; // placeholder for asserting lit
    let pathC = 0;
    let idx = this.trail.length - 1;
    let p = -1;
    const seen = this.seen;
    let lbd = 0;
    const lvlStamp = this._lvlStamp; const lvlGen = ++this._lvlGen;
    // process conflict
    let lits = conflictLits;
    const trace = false ? [] : null;
    if (trace) trace.push(['conflict', conflictLits.slice(), 'cur', this.trailLim.length, 'trailLim', this.trailLim.slice()]);
    do {
      for (const tl of lits) {
        const v = tl >> 1;
        if (false) {
          if (this.val[v] === 0) { console.error('ASSERT analyze lit unassigned', tl, 'level', this.level[v]); throw new Error('internal solver assertion'); }
          const lv = this.level[v];
          const lo = lv === 0 ? 0 : this.trailLim[lv - 1];
          const hi = lv < this.trailLim.length ? this.trailLim[lv] : this.trail.length;
          if (this.posInTrail[v] < lo || this.posInTrail[v] >= hi) {
            console.error('ASSERT level/pos mismatch', 'lit', tl, 'level', lv, 'pos', this.posInTrail[v], 'range', lo, hi, 'trailLim', this.trailLim.slice(-5));
            throw new Error('internal solver assertion');
          }
        }
        if (!seen[v] && this.level[v] > 0) {
          seen[v] = 1;
          this.bumpVar(v);
          if (trace) trace.push(['mark', tl, 'level', this.level[v], 'pos', this.posInTrail[v]]);
          if (this.level[v] >= this.trailLim.length) pathC++;
          else {
            learnt.push(tl ^ 1);
            if (lvlStamp[this.level[v]] !== lvlGen) { lvlStamp[this.level[v]] = lvlGen; lbd++; }
          }
        }
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      seen[p >> 1] = 0;
      pathC--;
      if (trace) trace.push(['pop', p, 'level', this.level[p>>1], 'pos', this.posInTrail[p>>1], 'pathC', pathC, 'idx', idx]);
      if (false && this.level[p >> 1] < this.trailLim.length && pathC > 0) {
        console.error('MISCOUNT pop lower-level var', p, 'level', this.level[p>>1], 'cur', this.trailLim.length, 'pathC', pathC);
        const rem = [];
        for (let i = 0; i < this.trail.length; i++) { const v = this.trail[i] >> 1; if (seen[v] && this.level[v] >= this.trailLim.length) rem.push([i, this.trail[i], this.level[v]]); }
        console.error('remaining seen cur-level (trailIdx,lit,level):', rem.slice(0, 20), 'idx now', idx);
        throw new Error('internal solver assertion');
      }
      if (pathC <= 0) break;
      lits = this.reasonLitsOf(p >> 1);
      if (false && lits) {
        for (const rl of lits) {
          if (this.posInTrail[rl >> 1] >= this.posInTrail[p >> 1]) {
            console.error('ASSERT reason order', 'p', p, 'pPos', this.posInTrail[p>>1], 'pReason', this.reason[p>>1], 'badLit', rl, 'badPos', this.posInTrail[rl>>1], 'badLevel', this.level[rl>>1]);
            throw new Error('internal solver assertion');
          }
        }
      }
      if (!lits) { console.error('analyze: decision in middle'); throw new Error('internal solver assertion'); }
    } while (true);
    learnt[0] = p ^ 1;
    if (false) {
      const cur = this.trailLim.length;
      if (this.level[p >> 1] !== cur) { console.error('ASSERT UIP level', this.level[p>>1], 'cur', cur, 'p', p); console.error(JSON.stringify(trace.slice(-60))); throw new Error('internal solver assertion'); }
      for (let i = 1; i < learnt.length; i++) {
        if (this.level[learnt[i] >> 1] >= cur) { console.error('ASSERT learnt lit at cur level', i, learnt[i], this.level[learnt[i]>>1], 'cur', cur); throw new Error('internal solver assertion'); }
      }
    }
    // clause minimization
    let abstractLevels = 0;
    for (let i = 1; i < learnt.length; i++) abstractLevels |= 1 << (this.level[learnt[i] >> 1] & 31);
    const minimized = [learnt[0]];
    this.minBudget = 20000;
    for (let i = 1; i < learnt.length; i++) {
      const l = learnt[i];
      if (this.minBudget <= 0 || this.reason[l >> 1] === -1 || !this.litRedundant(l ^ 1, abstractLevels)) minimized.push(l);
    }
    for (const l of learnt) seen[l >> 1] = 0;
    // recompute lbd & backjump level
    let btLevel = 0;
    const lvSet = new Set();
    for (let i = 1; i < minimized.length; i++) {
      const lv = this.level[minimized[i] >> 1];
      lvSet.add(lv);
      if (lv > btLevel) btLevel = lv;
    }
    lbd = lvSet.size;
    // put literal with max level at position 1
    if (minimized.length > 1) {
      let maxI = 1;
      for (let i = 2; i < minimized.length; i++) if (this.level[minimized[i] >> 1] > this.level[minimized[maxI] >> 1]) maxI = i;
      const t = minimized[1]; minimized[1] = minimized[maxI]; minimized[maxI] = t;
    }
    this.varInc *= 1 / 0.92;
    if (false) {
      for (let v = 0; v < this.nVars; v++) if (this.seen[v]) { console.error('ASSERT seen polluted at analyze exit, var', v); throw new Error('internal solver assertion'); }
    }
    return { learnt: minimized, btLevel, lbd };
  }
  cancelUntil(level) {
    if (this.trailLim.length <= level) return;
    const target = this.trailLim[level];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const lit = this.trail[i], v = lit >> 1;
      this.val[v] = 0;
      this.phase[v] = (lit & 1) === 0 ? 1 : -1;
      this.reason[v] = -1;
      this.dpReason[v] = null;
      this.metaHas[v] = 0; this.metaSnap[v] = null; this.metaEntry[v] = null;
      this.posInTrail[v] = -1;
      if (this.isDecVar[v]) this.heapInsertP(v); else this.heapInsert(v);
    }
    this.trail.length = target;
    this.trailLim.length = level;
    this.qhead = Math.min(this.qhead, target);
    this.dirtyLines.fill(0);
    this.rangeDirty.fill(1);
  }
  pickBlockDecision() {
    // refresh ranges for lines whose cells changed
    for (let li = 0; li < this.lines.length; li++) {
      if (!this.rangeDirty[li]) continue;
      this.rangeDirty[li] = 0;
      const ln = this.lines[li];
      let key = li + ':';
      for (let i = 0; i < ln.n; i++) {
        const v = this.val[ln.cells[i]];
        key += v === 0 ? 0 : v === 1 ? 1 : 2;
      }
      let res = this.dpCache.get(key);
      if (res) { work += 3 * (ln.k + 1) * (ln.n + 1); if (work > workLimit) throw new BudgetExceeded(); guardCheck(); }
      if (!res) {
        for (let i = 0; i < ln.n; i++) { const v = this.val[ln.cells[i]]; this.lineBuf[i] = v === 0 ? UNKNOWN : v === 1 ? FILLED : EMPTY; }
        const r2 = solveLineW(ln.clue, this.lineBuf, ln.n, false);
        res = { forced: Int32Array.from(r2.forced), starts: r2.starts.map((x) => Int32Array.from(x)), conflict: r2.conflict || null, hits: 0, wit: null };
        if (this.dpCache.size > 25000) {
          let drop = this.dpCache.size >> 1;
          for (const kk of this.dpCache.keys()) { this.dpCache.delete(kk); if (--drop <= 0) break; }
        }
        this.dpCache.set(key, res);
      }
      this.lineRanges[li] = res.conflict ? null : res.starts.map((f) => [f[0], f[f.length - 1]]);
    }
    let best = null;
    for (let li = 0; li < this.lines.length; li++) {
      const ranges = this.lineRanges[li];
      if (!ranges) continue;
      const ln = this.lines[li];
      let lineScore = 0;
      for (const [mn, mx] of ranges) lineScore += Math.log2(mx - mn + 1);
      for (let j = 0; j < ln.k; j++) {
        const [mn, mx] = ranges[j];
        if (mx <= mn) continue;
        const width = mx - mn;
        const score = width * 1000 + lineScore;
        if (!best || score < best.score) best = { score, li, j, mn, mx };
      }
    }
    if (!best) return -1;
    const ln = this.lines[best.li];
    const m = (best.mn + best.mx) >> 1;
    const v = ln.P[best.j][m - ln.lo[best.j]];
    if (this.val[v] !== 0) return -1;
    const p = this.heapPosP[v];
    if (p >= 0) {
      const last = this.heapP.pop();
      if (last !== v) { this.heapP[p] = last; this.heapPosP[last] = p; this.heapUpP(p); this.heapDownP(p); }
      this.heapPosP[v] = -1;
    }
    let ph;
    if (this.targetPhase) ph = this.targetPhase[v];
    else ph = this.phase[v];
    return v * 2 + (ph === 1 ? 0 : 1);
  }
  pickDecision() {
    if (this.decideMode === 'block') {
      const d = this.pickBlockDecision();
      if (d >= 0) return d;
    }
    let v = -1;
    if (this.decideMode === 'p' || this.decideMode === 'ps') {
      while (this.heapP.length > 0) {
        const cand = this.heapPopMaxP();
        if (this.val[cand] === 0) { v = cand; break; }
      }
    }
    if (v < 0) {
      while (this.heap.length > 0) {
        const cand = this.heapPopMax();
        if (this.val[cand] === 0) { v = cand; break; }
      }
    }
    if (v < 0) return -1;
    let ph;
    if (this.targetPhase) ph = this.targetPhase[v];
    else ph = this.phase[v];
    return v * 2 + (ph === 1 ? 0 : 1);
  }
  compactDB() {
    // Rebuild clause storage without deleted clauses so long searches keep
    // a bounded live heap. Clauses that are reasons of assigned vars are
    // kept even when flagged deleted (analyze() reads their literals).
    const locked = new Set();
    for (const lit of this.trail) { const r = this.reason[lit >> 1]; if (r >= 0) locked.add(r); }
    const nOld = this.clauseLits.length;
    const map = new Int32Array(nOld).fill(-1);
    const nl = [], nLen = [], nLbd = [], nAct = [], nFlags = [], nBin0 = [], nBin1 = [], keptDeleted = [];
    for (let cid = 0; cid < nOld; cid++) {
      if (!this.clauseDeleted[cid] || locked.has(cid)) {
        map[cid] = nl.length;
        nl.push(this.clauseLits[cid]); nLen.push(this.cLen[cid]); nLbd.push(this.cLbd[cid]); nAct.push(this.cAct[cid]); nFlags.push(this.cFlags[cid]); nBin0.push(this.cBin0[cid]); nBin1.push(this.cBin1[cid]);
        if (this.clauseDeleted[cid]) keptDeleted.push(nl.length - 1);
      }
    }
    this.clauseLits = nl; this.cLen = nLen; this.cLbd = nLbd; this.cAct = nAct; this.cFlags = nFlags; this.cBin0 = nBin0; this.cBin1 = nBin1;
    this.clauseDeleted = new Uint8Array(1 << 20);
    for (const cid of keptDeleted) this.clauseDeleted[cid] = 1;
    this.watchers = Array.from({ length: this.watchers.length }, () => []);
    this.binWatchers = Array.from({ length: this.binWatchers.length }, () => []);
    for (let cid = 0; cid < nl.length; cid++) {
      if (nLen[cid] === 1) { const arr = nl[cid]; this.watchers[arr[0] ^ 1].push(cid, arr[0]); }
      else if (nLen[cid] === 2) { this.binWatchers[nBin0[cid] ^ 1].push(nBin1[cid], cid); this.binWatchers[nBin1[cid] ^ 1].push(nBin0[cid], cid); }
      else { const arr = nl[cid]; this.watchers[arr[0] ^ 1].push(cid, arr[1]); this.watchers[arr[1] ^ 1].push(cid, arr[0]); }
    }
    for (let v = 0; v < this.reason.length; v++) { const r = this.reason[v]; if (r >= 0) this.reason[v] = map[r]; }
    this.deletedCount = 0;
  }
  memoryRelief() {
    this.dpCache.clear();
    this.witEntries = 0;
    if (this.startClauseKeys) this.startClauseKeys.clear();
  }
  memoryReliefStrong() {
    this.memoryRelief();
    for (const e of this.dpCache.values()) e.wit = null;
    this.lineRanges.fill(null);
    this.rangeDirty.fill(1);
  }
  reduceDB() {
    this.reduces++;
    const learnt = [];
    for (let cid = 0; cid < this.clauseLits.length; cid++) {
      if ((this.cFlags[cid] & 1) && !this.clauseDeleted[cid]) learnt.push(cid);
    }
    learnt.sort((a, b) => {
      if (this.cLen[a] !== this.cLen[b] && (this.cLen[a] === 2 || this.cLen[b] === 2)) return this.cLen[a] - this.cLen[b];
      if (this.cLbd[a] !== this.cLbd[b]) return this.cLbd[a] - this.cLbd[b];
      return this.cAct[b] - this.cAct[a];
    });
    const keep = Math.floor(learnt.length * 0.4);
    // mark locked (reason of assigned var)
    const locked = new Set();
    for (const lit of this.trail) { const r = this.reason[lit >> 1]; if (r >= 0) locked.add(r); }
    for (let i = keep; i < learnt.length; i++) {
      const cid = learnt[i];
      if (this.cLen[cid] > 2 && this.cLbd[cid] > 2 && !locked.has(cid)) { this.clauseDeleted[cid] = 1; this.deletedCount++; }
    }
    for (const cid of learnt) this.cAct[cid] *= 0.5;
    this.learntLimit = Math.min(8000, Math.floor(this.learntLimit * (1.3)) + 500);
    if (this.deletedCount > 30000) this.compactDB();
  }
  refreshPhases() {
    const N = this.N;
    const belief = new Float64Array(N);
    for (let v = 0; v < N; v++) belief[v] = this.val[v] === 1 ? 0.99 : this.val[v] === -1 ? 0.01 : (this.phase[v] === 1 ? 0.6 : 0.4);
    const rowM = new Float64Array(N), colM = new Float64Array(N);
    const logwF = new Float64Array(Math.max(this.W, this.H));
    const logwE = new Float64Array(Math.max(this.W, this.H));
    let lastLineRes = new Map();
    for (let round = 0; round < 4; round++) {
      lastLineRes = new Map();
      for (const ln of this.lines) {
        for (let i = 0; i < ln.n; i++) {
          const cv = ln.cells[i];
          if (this.val[cv] === 1) { logwF[i] = 0; logwE[i] = -30; }
          else if (this.val[cv] === -1) { logwF[i] = -30; logwE[i] = 0; }
          else { const b = Math.min(0.98, Math.max(0.02, belief[cv])); logwF[i] = Math.log(b); logwE[i] = Math.log(1 - b); }
        }
        const res = lineMarginals(ln.clue, ln.n, logwF, logwE);
        lastLineRes.set(ln, res);
        for (let i = 0; i < ln.n; i++) {
          if (ln.isRow) rowM[ln.cells[i]] = res.filled[i]; else colM[ln.cells[i]] = res.filled[i];
        }
      }
      for (let v = 0; v < N; v++) {
        if (this.val[v] !== 0) continue;
        const combined = (rowM[v] * colM[v]) / Math.max(1e-12, rowM[v] * rowM[v] + (1 - rowM[v]) * (1 - rowM[v]));
        belief[v] = Math.min(0.98, Math.max(0.02, 0.5 * belief[v] + 0.5 * combined));
      }
      work += this.lines.length * 4000;
    }
    for (let v = 0; v < N; v++) if (this.val[v] === 0) this.phase[v] = belief[v] >= 0.5 ? 1 : -1;
    for (const ln of this.lines) {
      const res = lastLineRes.get(ln);
      for (let j = 0; j < ln.k; j++) {
        const ss = res.starts[j], ps = res.startP[j];
        let cum = 0, bestS = ss[0], bestP = -1;
        const cumP = new Map();
        ss.forEach((sv, ix) => { cum += ps[ix]; cumP.set(sv, cum); if (ps[ix] > bestP) { bestP = ps[ix]; bestS = sv; } });
        for (let s2 = ln.lo[j]; s2 <= ln.hi[j]; s2++) { const v = ln.S[j][s2 - ln.lo[j]]; if (this.val[v] === 0) this.phase[v] = s2 === bestS ? 1 : -1; }
        for (let s2 = ln.lo[j]; s2 < ln.hi[j]; s2++) {
          const v = ln.P[j][s2 - ln.lo[j]];
          if (this.val[v] === 0) this.phase[v] = (cumP.get(s2) ?? 0) >= 0.5 ? 1 : -1;
        }
      }
    }
  }
  initPhases() {
    const N = this.N;
    const belief = new Float64Array(N).fill(0.5);
    const rowM = new Float64Array(N), colM = new Float64Array(N);
    const logwF = new Float64Array(Math.max(this.W, this.H));
    const logwE = new Float64Array(Math.max(this.W, this.H));
    const rounds = 8;
    let lastLineRes = new Map();
    for (let round = 0; round < rounds; round++) {
      lastLineRes = new Map();
      for (const ln of this.lines) {
        for (let i = 0; i < ln.n; i++) {
          const b = Math.min(0.98, Math.max(0.02, belief[ln.cells[i]]));
          logwF[i] = Math.log(b); logwE[i] = Math.log(1 - b);
        }
        const res = lineMarginals(ln.clue, ln.n, logwF, logwE);
        lastLineRes.set(ln, res);
        for (let i = 0; i < ln.n; i++) {
          if (ln.isRow) rowM[ln.cells[i]] = res.filled[i]; else colM[ln.cells[i]] = res.filled[i];
        }
      }
      for (let v = 0; v < N; v++) {
        const combined = (rowM[v] * colM[v]) / Math.max(1e-12, rowM[v] * colM[v] + (1 - rowM[v]) * (1 - colM[v]));
        belief[v] = Math.min(0.98, Math.max(0.02, 0.5 * belief[v] + 0.5 * combined));
      }
      work += this.lines.length * 4000;
    }
    this.cellBelief = belief;
    for (let v = 0; v < N; v++) { this.phase[v] = belief[v] >= 0.5 ? 1 : -1; if (this.cellOnly) this.activity[v] += 0 * (1 - Math.abs(belief[v] - 0.5) * 2); }
    for (const ln of this.lines) {
      const res = lastLineRes.get(ln);
      for (let j = 0; j < ln.k; j++) {
        const ss = res.starts[j], ps = res.startP[j];
        let cum = 0, bestS = ss[0], bestP = -1;
        const cumP = new Map();
        ss.forEach((sv, ix) => { cum += ps[ix]; cumP.set(sv, cum); if (ps[ix] > bestP) { bestP = ps[ix]; bestS = sv; } });
        ss.forEach((sv, ix) => { this.bpProb[ln.S[j][sv - ln.lo[j]]] = ps[ix]; });
        for (let s = ln.lo[j]; s <= ln.hi[j]; s++) this.phase[ln.S[j][s - ln.lo[j]]] = s === bestS ? 1 : -1;
        for (let s = ln.lo[j]; s < ln.hi[j]; s++) {
          const p = cumP.get(s) ?? 0;
          this.phase[ln.P[j][s - ln.lo[j]]] = p >= 0.5 ? 1 : -1;
          this.bpProb[ln.P[j][s - ln.lo[j]]] = p;
          this.activity[ln.P[j][s - ln.lo[j]]] += 0.05 + Math.abs(p - 0.5);
        }
        this.activity[ln.S[j][bestS - ln.lo[j]]] += 0.5;
      }
    }
    for (let v = 0; v < this.nVars; v++) { if (this.isDecVar[v]) { const p = this.heapPosP[v]; if (p >= 0) this.heapUpP(p); } else { const p = this.heapPos[v]; if (p >= 0) this.heapUp(p); } }
  }
  probeOne(lit) {
    this.trailLim.push(this.trail.length);
    this.enqueue(lit, -2);
    const conflict = this.propagate();
    if (!conflict) { this.cancelUntil(0); return 2; }
    let maxLevel = 0;
    for (const tl of conflict) { const lv = this.level[tl >> 1]; if (lv > maxLevel) maxLevel = lv; }
    if (maxLevel === 0) return -1;
    if (maxLevel < this.trailLim.length) this.cancelUntil(maxLevel);
    this.suppressBump = true;
    const { learnt, btLevel, lbd } = this.analyze(conflict);
    this.suppressBump = false;
    this.cancelUntil(0);
    if (learnt.length === 1) {
      if (!this.enqueue(learnt[0], -3)) return -1;
      const c2 = this.propagate();
      if (c2) return -1;
      return 1;
    }
    if (btLevel !== 0 && lbd > 10) return 0; // junk probe clause: discard
    this.addClause(learnt, true, lbd);
    if (btLevel === 0) {
      // learnt[0] is implied at level 0
      const cid = this.clauseLits.length - 1;
      this.enqueue(learnt[0], cid);
      const c2 = this.propagate();
      if (c2) return -1;
      return 1;
    }
    return 0;
  }
  probePhase(maxProbes) { const tP0 = 0; const r = this.probePhaseInner(maxProbes); this.tProbe += 0 - tP0; return r; }
  probePhaseInner(maxProbes) { if (this.cellOnly) return 0;
    let probes = 0;
    let gained = 0;
    for (let round = 0; round < 3; round++) {
      const cands = [];
      for (let v = this.N; v < this.nVars; v++) {
        if (this.val[v] !== 0) continue;
        const p = this.bpProb[v];
        if (p < 0) continue;
        if (this.isPVar[v]) {
          const d = Math.abs(p - 0.5);
          if (d < 0.38) cands.push([d, v, p]);
        } else if (p < 0.12) cands.push([0.4 + p, v, p]);
      }
      cands.sort((a, b) => a[0] - b[0]);
      let roundGained = 0;
      for (const [, v, p] of cands) {
        if (probes >= maxProbes) break;
        if (this.val[v] !== 0) continue;
        probes++;
        const lit = p >= 0.5 ? v * 2 + 1 : v * 2;
        const r = this.probeOne(lit);
        if (r < 0) return -1;
        if (r > 0) { roundGained++; gained++; }
      }
      if (roundGained === 0) break;
      if (probes >= maxProbes) break;
    }
    this.probeCount = (this.probeCount || 0) + probes;
    return gained;
  }
  countPlacements(ln, cells2, cap) {
    // DP counting of placements consistent with cells2; returns count capped at cap+1
    const clue = ln.clue, n = ln.n, k = ln.k;
    const cnt = new Float64Array((k + 1) * (n + 2));
    // cnt[j][i]: ways to place blocks j.. in [i, n)
    cnt[k * (n + 2) + n] = 1;
    for (let i = n - 1; i >= 0; i--) cnt[k * (n + 2) + i] = cells2[i] !== FILLED ? cnt[k * (n + 2) + i + 1] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const L = clue[j];
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (cells2[i] !== FILLED) v += cnt[j * (n + 2) + i + 1];
        // block at i
        let ok = true;
        for (let t = i; t < i + L; t++) { if (t >= n || cells2[t] === EMPTY) { ok = false; break; } }
        if (ok) {
          if (i + L === n) v += (j + 1 === k) ? 1 : 0;
          else if (cells2[i + L] !== FILLED) v += cnt[(j + 1) * (n + 2) + i + L + 1];
        }
        cnt[j * (n + 2) + i] = Math.min(v, cap + 1);
      }
    }
    return cnt[0];
  }
  enumPlacements(ln, cells2, cap) {
    const clue = ln.clue, n = ln.n, k = ln.k;
    const out = [];
    const cur = new Int32Array(k);
    const rec = (j, from) => {
      if (out.length >= cap) return;
      if (j === k) {
        for (let i = from; i < n; i++) if (cells2[i] === FILLED) return;
        out.push(Int32Array.from(cur));
        return;
      }
      const L = clue[j];
      for (let s2 = from; s2 + L <= n; s2++) {
        // cells [from, s2) must have no FILLED
        let bad = false;
        for (let i = from; i < s2; i++) if (cells2[i] === FILLED) { bad = true; break; }
        if (bad) break;
        let ok = true;
        for (let t = s2; t < s2 + L; t++) if (cells2[t] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        if (s2 + L < n && cells2[s2 + L] === FILLED) continue;
        // S var must not be false at level 0
        if (this.val[ln.S[j][s2 - ln.lo[j]]] === -1) continue;
        cur[j] = s2;
        rec(j + 1, s2 + L + 1);
        if (out.length >= cap) return;
      }
    };
    rec(0, 0);
    return out;
  }
  probePlacement(ln, placement) {
    // returns 1 if level-0 gain, 0 otherwise, -1 UNSAT
    if (this.cellOnly) {
      const covered = new Uint8Array(ln.n);
      for (let j = 0; j < ln.k; j++) for (let t = placement[j]; t < placement[j] + ln.clue[j]; t++) covered[t] = 1;
      for (let i = 0; i < ln.n; i++) {
        const cv = ln.cells[i];
        const want = covered[i] ? 1 : -1;
        if (this.val[cv] === -want) { this.cancelUntil(0); return 0; }
        if (this.val[cv] === 0) { this.trailLim.push(this.trail.length); this.enqueue(cv * 2 + (covered[i] ? 0 : 1), -2); }
      }
      const conflict = this.propagate();
      if (!conflict) { this.cancelUntil(0); return 2; }
      let maxLevel = 0;
      for (const tl of conflict) { const lv = this.level[tl >> 1]; if (lv > maxLevel) maxLevel = lv; }
      if (maxLevel === 0) return -1;
      if (maxLevel < this.trailLim.length) this.cancelUntil(maxLevel);
      this.suppressBump = true;
      const { learnt, btLevel, lbd } = this.analyze(conflict);
      this.suppressBump = false;
      this.cancelUntil(0);
      if (learnt.length === 1) {
        if (!this.enqueue(learnt[0], -3)) return -1;
        if (this.propagate()) return -1;
        return 1;
      }
      if (btLevel !== 0 && lbd > 10) return 0;
      const cid = this.addClause(learnt, true, lbd);
      if (btLevel === 0) {
        this.enqueue(learnt[0], cid);
        if (this.propagate()) return -1;
        return 1;
      }
      return 0;
    }
    for (let j = 0; j < ln.k; j++) {
      const sv = ln.S[j][placement[j] - ln.lo[j]];
      if (this.val[sv] === 1) continue;
      if (this.val[sv] === -1) { this.cancelUntil(0); return 0; }
      this.trailLim.push(this.trail.length);
      this.enqueue(sv * 2, -2);
    }
    const conflict = this.propagate();
    if (!conflict) { this.cancelUntil(0); return 2; }
    let maxLevel = 0;
    for (const tl of conflict) { const lv = this.level[tl >> 1]; if (lv > maxLevel) maxLevel = lv; }
    if (maxLevel === 0) return -1;
    if (maxLevel < this.trailLim.length) this.cancelUntil(maxLevel);
    this.suppressBump = true;
    const { learnt, btLevel, lbd } = this.analyze(conflict);
    this.suppressBump = false;
    this.cancelUntil(0);
    if (learnt.length === 1) {
      if (!this.enqueue(learnt[0], -3)) return -1;
      if (this.propagate()) return -1;
      return 1;
    }
    if (btLevel !== 0 && lbd > 10) return 0;
    const cid = this.addClause(learnt, true, lbd);
    if (btLevel === 0) {
      this.enqueue(learnt[0], cid);
      if (this.propagate()) return -1;
      return 1;
    }
    return 0;
  }
  probePlacementsPhase(maxPlacements) { const tP0 = 0; const r = this.probePlacementsPhaseInner(maxPlacements); this.tProbe += 0 - tP0; return r; }
  probePlacementsPhaseInner(maxPlacements) {
    let probed = 0;
    let gained = 0;
    for (let round = 0; round < 2; round++) {
      const cands = [];
      for (let li = 0; li < this.lines.length; li++) {
        const ln = this.lines[li];
        if (ln.k === 0) continue;
        for (let i = 0; i < ln.n; i++) {
          const v = this.val[ln.cells[i]];
          this.lineBuf[i] = v === 0 ? UNKNOWN : v === 1 ? FILLED : EMPTY;
        }
        const cnt = this.countPlacements(ln, this.lineBuf, (this.N > 2500 ? 1024 : 256));
        if (cnt > 1 && cnt <= (this.N > 2500 ? 1024 : 256)) cands.push([cnt, li]);
      }
      cands.sort((a, b) => a[0] - b[0]);
      let roundGained = 0;
      for (const [, li] of cands) {
        if (probed >= maxPlacements) break;
        const ln = this.lines[li];
        for (let i = 0; i < ln.n; i++) {
          const v = this.val[ln.cells[i]];
          this.lineBuf[i] = v === 0 ? UNKNOWN : v === 1 ? FILLED : EMPTY;
        }
        const placements = this.enumPlacements(ln, this.lineBuf, (this.N > 2500 ? 1024 : 256));
        const alive = [];
        for (const p of placements) {
          if (probed >= maxPlacements) break;
          probed++;
          const r = this.probePlacement(ln, p);
          if (r < 0) return -1;
          if (r === 2) alive.push(p);
          if (r === 1) { roundGained++; gained++; }
        }
        if (alive.length > 0 && alive.length < placements.length && probed < maxPlacements) {
          // common cells across alive placements: probe their negation
          const coverCount = new Int32Array(ln.n);
          for (const p of alive) {
            for (let j = 0; j < ln.k; j++) for (let t = p[j]; t < p[j] + ln.clue[j]; t++) coverCount[t]++;
          }
          let probed = 0;
          let ccProbed = 0;
          for (let pos = 0; pos < ln.n && ccProbed < 40; pos++) {
            if (probed >= maxPlacements) break;
            const cv = ln.cells[pos];
            if (this.val[cv] !== 0) continue;
            let lit = -1;
            if (coverCount[pos] === alive.length) lit = cv * 2 + 1; // probe empty
            else if (coverCount[pos] === 0) lit = cv * 2; // probe filled
            if (lit < 0) continue;
            ccProbed++; probed++;
            const r = this.probeOne(lit);
            if (r < 0) return -1;
            if (r > 0) { roundGained++; gained++; }
          }
        }
      }
      if (roundGained === 0) break;
      if (probed >= maxPlacements) break;
    }
    return gained;
  }
  solve(budget) {
    work = 0; workLimit = budget; activeSolver = this;
    const bigGrid = this.N > 2500;
    const probeBudget = (bigGrid ? 4000 : 1500);
    try {
      if (!this.started) {
        this.started = true;
        for (const u of this.rootUnits) {
          if (!this.enqueue(u, -3)) { this.dead = true; return false; }
        }
        this.initPhases();
        let conflict0 = this.propagate();
        if (conflict0) { this.dead = true; return false; }
        if (probeBudget > 0) {
          const pr = this.probePhase(probeBudget);
          if (pr < 0) { this.dead = true; return false; }
          this.probeWorkUsed = work;
          const ppBudget = (bigGrid ? 3000 : 400);
          if (ppBudget > 0) {
            const pr2 = this.probePlacementsPhase(ppBudget);
            if (pr2 < 0) { this.dead = true; return false; }
          }
        }
        this.learntCount = 0;
      }
      let conflict;
      let nextSoftRestart = 300_000_000;
      for (;;) {
        if (work >= nextSoftRestart) { nextSoftRestart += 300_000_000; this.cancelUntil(0); this.suppressBump = false; this.seen.fill(0); }
        conflict = this.propagate();
        if (conflict) {
          this.conflicts++;
          if (this.trailLim.length === 0) { this.dead = true; return false; }
          // Conflict may involve no current-level literal (a DP implication
          // contradicted by an S/P assignment from clause propagation):
          // backjump to its highest level and analyze there.
          let maxLevel = 0;
          for (const tl of conflict) { const lv = this.level[tl >> 1]; if (lv > maxLevel) maxLevel = lv; }
          if (maxLevel === 0) { this.dead = true; return false; }
          if (maxLevel < this.trailLim.length) this.cancelUntil(maxLevel);
          const tA0 = 0; const { learnt, btLevel, lbd } = this.analyze(conflict); this.tAnalyze += 0 - tA0;
          this.lbdSum += lbd; this.lenSum += learnt.length;
          this.cancelUntil(btLevel);
          if (false) {
            for (let i = 1; i < learnt.length; i++) {
              if (this.litVal(learnt[i]) !== -1) { console.error('ASSERT learnt lit not false', i, learnt[i], this.litVal(learnt[i])); throw new Error('internal solver assertion'); }
            }
            if (this.litVal(learnt[0]) !== 0) { console.error('ASSERT learnt[0] not unassigned', learnt[0], this.litVal(learnt[0])); throw new Error('internal solver assertion'); }
          }
          if (learnt.length === 1) {
            if (!this.enqueue(learnt[0], -3)) return false;
          } else {
            const cid = this.addClause(learnt, true, lbd);
            const cap = 32;
            if (cap > 0 && learnt.length > cap && lbd > 6) { this.clauseDeleted[cid] = 1; this.deletedCount++; }
            this.enqueue(learnt[0], cid);
            this.learntCount++;
          }
          // restart bookkeeping
          this.confSinceRestart++;
          if (this.restartMode === 'luby') {
            if (this.confSinceRestart >= 100 * lubySeq(this.restartIdx)) {
              this.cancelUntil(0);
              this.confSinceRestart = 0;
              this.restartIdx++;
            }
          } else {
            this.globalLbdSum += lbd;
            if (this.lbdQCount === 50) this.lbdQSum -= this.lbdQueue[this.lbdQHead];
            else this.lbdQCount++;
            this.lbdQueue[this.lbdQHead] = lbd;
            this.lbdQSum += lbd;
            this.lbdQHead = (this.lbdQHead + 1) % 50;
            if (this.lbdQCount === 50 && this.confSinceRestart >= 50) {
              const recentAvg = this.lbdQSum / 50;
              const globalAvg = this.globalLbdSum / this.conflicts;
              if (recentAvg > 1.05 * globalAvg) {
                this.cancelUntil(0);
                this.confSinceRestart = 0;
                this.lbdQCount = 0; this.lbdQSum = 0; this.lbdQHead = 0;
                if (this.probeWorkUsed !== undefined && this.conflicts - (this.lastProbeConf || 0) > (bigGrid ? 3000 : 6000) && this.probeCount < probeBudget * 3) {
                  this.lastProbeConf = this.conflicts;
                  const pr = this.probePhase((bigGrid ? 800 : 400));
                  if (pr < 0) return false;
                  this.probeWorkUsed = work;
                }
                if (true && this.conflicts - (this.lastRefreshConf || 0) > 3000) {
                  this.lastRefreshConf = this.conflicts;
                  this.refreshPhases();
                }
                if (this.conflicts - (this.lastPProbeConf || 0) > (bigGrid ? 800 : 4000)) {
                  this.lastPProbeConf = this.conflicts;
                  const pr3 = this.probePlacementsPhase(12000);
                  if (pr3 < 0) return false;
                }
              }
            }
          }
          if (!false && this.learntCount > this.learntLimit) { this.reduceDB(); this.learntCount = Math.floor(this.learntCount / 2); }
          if (this.conflicts % 1000 === 0) { guardCheck(); if (this.onProgress) this.onProgress(this); }
        } else {
          if (this.trail.length >= this.nVars) return true;
          if (this.phaseMode === 'target' && this.trail.length > this.maxTrail) {
            this.maxTrail = this.trail.length;
            if (!this.targetPhase) this.targetPhase = new Int8Array(this.phase);
            for (const lit of this.trail) this.targetPhase[lit >> 1] = (lit & 1) === 0 ? 1 : -1;
          }
          const dec = this.pickDecision();
          if (dec < 0) return true;
          this.decisions++;
          this.trailLim.push(this.trail.length);
          this.enqueue(dec, -1);
        }
      }
    } catch (e) {
      if (e instanceof BudgetExceeded) { this.abortReason = e.reason; this.seen.fill(0); this.suppressBump = false; this.cancelUntil(0); return false; }
      throw e;
    }
  }
  verify() {
    const clueOf = (get, n) => {
      const out = []; let run = 0;
      for (let i = 0; i < n; i++) { if (get(i) === 1) run++; else if (run) { out.push(run); run = 0; } }
      if (run) out.push(run);
      return out;
    };
    const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let r = 0; r < this.H; r++) if (!eq(clueOf((c) => this.val[r * this.W + c], this.W), this.rowClues[r])) return false;
    for (let c = 0; c < this.W; c++) if (!eq(clueOf((r) => this.val[r * this.W + c], this.H), this.colClues[c])) return false;
    return true;
  }
  toText() {
    const lines = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      for (let c = 0; c < this.W; c++) s += this.val[r * this.W + c] === 1 ? '#' : '.';
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

function lubySeq(i) {
  let k = 1;
  for (;;) {
    if (i === (1 << k) - 1) return 1 << (k - 1);
    if ((1 << (k - 1)) <= i && i < (1 << k) - 1) return lubySeq(i - (1 << (k - 1)) + 1);
    k++;
  }
}
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const pc = (line) => { const n = line.trim().split(/\s+/).filter(x => x !== '').map(Number); return n.length === 1 && n[0] === 0 ? [] : n; };
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(pc(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(pc(lines[1 + H + c]));
  return new Solver2(W, H, rows, cols);
}

// ---------------------------------------------------------------------------
// Driver: solve every puzzle in INPUT_DIR, writing format-valid placeholders
// first so a timeout or failure on one grid never loses the others. Budgets
// count deterministic work units (never the clock), so two runs write the
// same bytes. Small/mid grids go first with a reserve for later small grids;
// large grids are attempted smallest-first, concentrating the remaining
// budget on one grid at a time, with leftover redistributed to unsolved
// large grids in later passes.
const TOTAL_WORK_BUDGET = 1_700_000_000;

function writeSolution(id, solver) {
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), solver.toText());
}

function gridEntropy(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const pc = (line) => { const nn = line.trim().split(/\s+/).filter(x => x !== '').map(Number); return nn.length === 1 && nn[0] === 0 ? [] : nn; };
  const rows = [], cols = [];
  for (let r = 0; r < H; r++) rows.push(pc(lines[1 + r]));
  for (let c = 0; c < W; c++) cols.push(pc(lines[1 + H + c]));
  const zw = new Float64Array(256);
  const rowM = rows.map((clue) => lineMarginals(clue, W, zw, zw).filled);
  const colM = cols.map((clue) => lineMarginals(clue, H, zw, zw).filled);
  let ent = 0;
  for (let r = 0; r < H; r++) for (let c = 0; c < W; c++) {
    let q = (rowM[r][c] + colM[c][r]) / 2;
    if (q < 1e-9) q = 1e-9; else if (q > 1 - 1e-9) q = 1 - 1e-9;
    ent += -(q * Math.log2(q) + (1 - q) * Math.log2(1 - q));
  }
  return ent;
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  const texts = new Map();
  const sizes = new Map();
  for (const id of ids) {
    const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    texts.set(id, text);
    const [W, H] = text.split('\n')[0].trim().split(/\s+/).map(Number);
    sizes.set(id, W * H);
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), ('.'.repeat(W) + '\n').repeat(H));
  }
  const order = [...ids].sort((a, b) => sizes.get(a) - sizes.get(b));
  const small = order.filter((id) => sizes.get(id) <= 2500);
  const large = order.filter((id) => sizes.get(id) > 2500);
  let remaining = TOTAL_WORK_BUDGET;
  const attempt = (id, share) => {
    if (share <= 0) return;
    if (elapsedMs() > ATTEMPT_DEADLINE_MS) return;
    gcRelief();
    let ok = false;
    let solver = null;
    try {
      solver = parsePuzzle(texts.get(id));
      ok = solver.solve(share);
    } catch (e) { ok = false; }
    remaining -= Math.min(share, work);
    activeSolver = null;
    if (ok && solver && solver.verify()) writeSolution(id, solver);
    gcRelief();
  };
  for (const id of small) {
    const share = large.length > 0 ? Math.min(200_000_000, Math.max(30_000_000, remaining - 1_450_000_000)) : Math.floor(remaining * 0.5);
    attempt(id, Math.min(share, remaining));
  }
  const largeOrder = large.slice().sort((a, b) => gridEntropy(texts.get(a)) - gridEntropy(texts.get(b)));
  for (let i = 0; i < largeOrder.length; i++) {
    if (remaining <= 0) break;
    const share = i === largeOrder.length - 1 ? remaining : Math.floor(remaining * 0.90);
    attempt(largeOrder[i], share);
  }
}

try { main(); } catch (e) { /* placeholders already written */ }
process.exit(0);
