// Nonogram solver for make.fun's nonogram-solver-01-run-20261202.
//
// Method: a complete line solver (forward/backward dynamic programming over
// block placements finds every cell value that some valid placement of the
// line allows, and fixes the cells only one value allows) serves as the
// propagator inside a CDCL search: VSIDS decisions with target phases,
// line propagation interleaved with watched-literal nogood propagation,
// 1UIP-style conflict analysis with recursive clause minimization, LBD-based
// clause deletion, and Glucose-style adaptive restarts. Periodically the
// placements of the most constrained line are probed: dead placements become
// nogood clauses and cells common to all surviving placements are implied.
// The drawn puzzles are dense random grids where line solving alone fixes
// almost nothing and plain backtracking thrashes; conflict learning plus
// probing is what makes the small and mid tiers tractable. All budgets count
// DP work, never the clock, and the only randomness is a fixed-seed PRNG, so
// two runs write the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Total DP work units for the whole set (calibrated so the worst case stays
// well inside the 60 s wall on a slower grader machine).
const TOTAL_WORK_BUDGET = 700_000_000;

let work = 0;
const RESTART_MODE = 'glucose'; // 'glucose' | 'luby'
const BUMP_FACTOR = 1.05; // DP work spent in the current search
let workLimit = Infinity;

class BudgetExceeded extends Error {}

// Deterministic PRNG (mulberry32), used only for tie-breaking.
function makeRng(seed) {
  let a = seed >>> 0;
  return function () {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------------------
// Line solver: O(n*k) placement DP.
//
// F[j][i]: blocks 0..j-1 fit in cells[0..i-1] and cell i-1 is empty (clean
// end; i = 0 is vacuously clean). B[j][i]: blocks j..k-1 fit in
// cells[i..n-1] from a clean start (cell i-1 is the separator). A block j
// placed at [s, s+L) is valid when F[j][s], no known-empty inside, and the
// suffix after its separator fits. Cell pos can be filled when a valid
// block covers it; cell pos can be empty when some split j has blocks
// 0..j-1 fitting in cells[0..pos-1] (G: F, or block j-1 ending at pos-1)
// and blocks j.. fitting from pos+1. Counting versions FC/BC give the
// placement total and per-cell filled counts.
// ---------------------------------------------------------------------------

const MAXN = 70;
const MAXK = 36;
const STRIDE = MAXN + 2;
const F = new Uint8Array((MAXK + 1) * STRIDE);
const B = new Uint8Array((MAXK + 1) * STRIDE);
const FC = new Float64Array((MAXK + 1) * STRIDE);
const BC = new Float64Array((MAXK + 1) * STRIDE);
const preE = new Int32Array(MAXN + 1);
const G = new Uint8Array((MAXK + 1) * STRIDE);
const minEnd = new Int32Array(MAXK + 1);
const maxStart = new Int32Array(MAXK + 1);
const diffArr = new Float64Array(MAXN + 2);
const COUNT_CAP = 1e18;

// Solve one line. cells: Int8Array length n. Fills forcedOut with
// [pos, value] pairs; returns false on contradiction. With counts=true,
// returns { total, filledCount }.
function solveLine(clue, cells, n, forcedOut, counts) {
  const k = clue.length;
  work += 3 * (k + 1) * (n + 1);
  if (work > workLimit) throw new BudgetExceeded();
  preE[0] = 0;
  for (let i = 0; i < n; i++) preE[i + 1] = preE[i] + (cells[i] === EMPTY ? 1 : 0);
  // Feasible ranges: minEnd[j] = min cells for j blocks with clean end;
  // maxStart[j] = latest start of block j.
  let acc = 0;
  for (let j = 0; j <= k; j++) {
    minEnd[j] = acc;
    if (j < k) acc += clue[j] + 1;
  }
  acc = 0;
  for (let j = k - 1; j >= 0; j--) {
    acc += clue[j];
    maxStart[j] = n - acc;
    acc += 1;
  }
  for (let j = 0; j <= k; j++) F.fill(0, j * STRIDE, j * STRIDE + n + 1);
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] && cells[i - 1] !== FILLED ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    const row = j * STRIDE;
    const prev = (j - 1) * STRIDE;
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
    const L = clue[j];
    const row = j * STRIDE;
    const next = (j + 1) * STRIDE;
    for (let i = maxStart[j]; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED && B[row + i + 1]) v = 1;
      if (preE[i + L] - preE[i] === 0) {
        if (i + L === n) {
          if (j + 1 === k) v = 1;
        } else if (cells[i + L] !== FILLED && B[next + i + L + 1]) v = 1;
      }
      B[row + i] = v;
    }
  }
  let anyAccept = F[k * STRIDE + n] === 1;
  if (!anyAccept && k > 0) {
    const L = clue[k - 1];
    anyAccept = F[(k - 1) * STRIDE + n - L] === 1 && preE[n] - preE[n - L] === 0;
  }
  if (!anyAccept) return false;
  diffArr.fill(0, 0, n + 2);
  const starts = counts ? [] : null;
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    const row = j * STRIDE;
    const list = counts ? [] : null;
    const sMax = maxStart[j];
    for (let s = minEnd[j]; s <= sMax; s++) {
      if (!F[row + s] || preE[s + L] - preE[s] !== 0) continue;
      const e = s + L;
      const suffixOk = e === n ? j + 1 === k : cells[e] !== FILLED && B[(j + 1) * STRIDE + e + 1] === 1;
      if (suffixOk) {
        diffArr[s] += 1;
        diffArr[e] -= 1;
        if (list) list.push(s);
      }
    }
    if (list) starts.push(list);
  }
  // G[j][pos]: blocks 0..j-1 fit in cells[0..pos-1] ending cleanly at pos
  // (F, or block j-1 ending exactly at pos-1).
  for (let j = 0; j <= k; j++) {
    const row = j * STRIDE;
    for (let pos = 0; pos <= n; pos++) G[row + pos] = F[row + pos];
  }
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    const row = j * STRIDE;
    const prev = (j - 1) * STRIDE;
    for (let pos = minEnd[j] - 1; pos <= n; pos++) {
      if (!G[row + pos] && F[prev + pos - L] && preE[pos] - preE[pos - L] === 0) G[row + pos] = 1;
    }
  }
  forcedOut.length = 0;
  let cover = 0;
  for (let pos = 0; pos < n; pos++) {
    cover += diffArr[pos];
    if (cells[pos] !== UNKNOWN) continue;
    const canF = cover > 0;
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (G[j * STRIDE + pos] && B[j * STRIDE + pos + 1]) {
        canE = true;
        break;
      }
    }
    if (!canF && !canE) return false;
    if (canF && !canE) forcedOut.push(pos, FILLED);
    else if (canE && !canF) forcedOut.push(pos, EMPTY);
  }
  if (!counts) return true;
  work += 3 * (k + 1) * (n + 1);
  for (let j = 0; j <= k; j++) {
    FC.fill(0, j * STRIDE, j * STRIDE + n + 1);
    BC.fill(0, j * STRIDE, j * STRIDE + n + 2);
  }
  FC[0] = 1;
  for (let i = 1; i <= n; i++) FC[i] = cells[i - 1] !== FILLED ? FC[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    const row = j * STRIDE;
    const prev = (j - 1) * STRIDE;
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
    const L = clue[j];
    const row = j * STRIDE;
    const next = (j + 1) * STRIDE;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILLED) v += BC[row + i + 1];
      if (i + L <= n && preE[i + L] - preE[i] === 0) {
        if (i + L === n) {
          if (j + 1 === k) v += 1;
        } else if (cells[i + L] !== FILLED) v += BC[next + i + L + 1];
      }
      BC[row + i] = Math.min(COUNT_CAP, v);
    }
  }
  let total = FC[k * STRIDE + n];
  if (k > 0 && preE[n] - preE[n - clue[k - 1]] === 0) total += FC[(k - 1) * STRIDE + n - clue[k - 1]];
  diffArr.fill(0, 0, n + 2);
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    const row = j * STRIDE;
    for (const s of starts[j]) {
      const e = s + L;
      const suf = e === n ? 1 : BC[(j + 1) * STRIDE + e + 1];
      const wgt = FC[row + s] * suf;
      if (wgt > 0) {
        diffArr[s] += wgt;
        diffArr[e] -= wgt;
      }
    }
  }
  const filledCount = new Float64Array(n);
  cover = 0;
  for (let pos = 0; pos < n; pos++) {
    cover += diffArr[pos];
    filledCount[pos] = Math.min(COUNT_CAP, cover);
  }
  return { total: Math.min(COUNT_CAP, total), filledCount, starts };
}

// Enumerate placements of a line from its valid block starts (flat
// [pos, value, ...] over unknown cells), capped.
function enumeratePlacements(clue, cells, n, starts, cap) {
  const k = clue.length;
  const out = [];
  const assign = new Int8Array(n).fill(EMPTY);
  const rec = (j, minPos) => {
    if (out.length >= cap) return;
    if (j === k) {
      const p = [];
      for (let i = 0; i < n; i++) if (cells[i] === UNKNOWN) p.push(i, assign[i]);
      out.push(p);
      return;
    }
    const L = clue[j];
    for (const s of starts[j]) {
      if (s < minPos) continue;
      for (let i = s; i < s + L; i++) assign[i] = FILLED;
      rec(j + 1, s + L + 1);
      for (let i = s; i < s + L; i++) assign[i] = EMPTY;
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

const countCache = new Map();
const solveCache = new Map();

function lubySeq(i) {
  let k = 1;
  for (;;) {
    if (i === (1 << k) - 1) return 1 << (k - 1);
    if ((1 << (k - 1)) <= i && i < (1 << k) - 1) return lubySeq(i - (1 << (k - 1)) + 1);
    k++;
  }
}

class Solver {
  constructor(width, height, rowClues, colClues) {
    this.W = width;
    this.H = height;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.N = width * height;
    this.grid = new Int8Array(this.N);
    this.rowCells = [];
    for (let r = 0; r < height; r++) {
      const a = [];
      for (let c = 0; c < width; c++) a.push(r * width + c);
      this.rowCells.push(a);
    }
    this.colCells = [];
    for (let c = 0; c < width; c++) {
      const a = [];
      for (let r = 0; r < height; r++) a.push(r * width + c);
      this.colCells.push(a);
    }
    this.lineBuf = new Int8Array(Math.max(width, height));
    this.forced = [];
    this.rowUnk = new Int32Array(height).fill(width);
    this.colUnk = new Int32Array(width).fill(height);
    // CDCL state
    this.trail = [];
    this.posInTrail = new Int32Array(this.N).fill(-1);
    this.level = 0;
    this.watchHead = 0; // trail index up to which watches are processed
    this.lineQueue = []; // line ids (row r, or H + col c) awaiting a solve
    this.lineQueueHead = 0;
    this.lineInQueue = new Uint8Array(height + width);
    this.pendingConflict = null;
    this.activity = new Float64Array(this.N);
    this.phase = new Int8Array(this.N).fill(EMPTY);
    this.bumpInc = 1;
    this.clauses = []; // {lits: [{cell,val}], watch:[i,j], act, deleted, lbd}
    this.watchers = new Map(); // cell -> array of clause ids
    this.seen = new Uint8Array(this.N);
    this.conflicts = 0;
    this.rng = makeRng(987654321);
    this.targetPhase = null;
    this.maxTrailLen = 0;
  }

  bump(cell) {
    this.activity[cell] += this.bumpInc;
    if (this.activity[cell] > 1e100) {
      for (let i = 0; i < this.N; i++) this.activity[i] *= 1e-100;
      this.bumpInc *= 1e-100;
    }
  }

  assign(cell, value, antecedents) {
    this.grid[cell] = value;
    this.posInTrail[cell] = this.trail.length;
    this.trail.push({ cell, value, level: this.level, antecedents });
    this.rowUnk[(cell / this.W) | 0]--;
    this.colUnk[cell % this.W]--;
  }

  backjump(targetLevel) {
    while (this.trail.length > 0 && this.trail[this.trail.length - 1].level > targetLevel) {
      const a = this.trail.pop();
      this.grid[a.cell] = UNKNOWN;
      this.posInTrail[a.cell] = -1;
      this.phase[a.cell] = a.value;
      this.rowUnk[(a.cell / this.W) | 0]++;
      this.colUnk[a.cell % this.W]++;
    }
    this.level = targetLevel;
    this.watchHead = this.trail.length;
    this.lineQueue.length = 0;
    this.lineQueueHead = 0;
    this.lineInQueue.fill(0);
    this.pendingConflict = null;
  }

  seedLines(cell) {
    const r = (cell / this.W) | 0;
    const c = this.H + (cell % this.W);
    if (!this.lineInQueue[r]) {
      this.lineInQueue[r] = 1;
      this.lineQueue.push(r);
    }
    if (!this.lineInQueue[c]) {
      this.lineInQueue[c] = 1;
      this.lineQueue.push(c);
    }
  }

  extract(isRow, idx) {
    const cells = isRow ? this.rowCells[idx] : this.colCells[idx];
    for (let i = 0; i < cells.length; i++) this.lineBuf[i] = this.grid[cells[i]];
    return cells.length;
  }

  // Antecedents for a line implication: trail indices of the line's
  // assigned cells.
  lineAntecedents(isRow, idx) {
    const cells = isRow ? this.rowCells[idx] : this.colCells[idx];
    const out = [];
    for (const c of cells) {
      const p = this.posInTrail[c];
      if (p >= 0) out.push(p);
    }
    return out;
  }

  // Process watched clauses for a newly assigned cell. Returns a conflict
  // clause id, or -1. May assign unit literals (appended to trail).
  processWatches(cell, value) {
    const list = this.watchers.get(cell);
    if (!list) return -1;
    for (let li = 0; li < list.length; li++) {
      const cid = list[li];
      const clause = this.clauses[cid];
      if (clause.deleted) continue;
      const lits = clause.lits;
      // Find which watched literal is this cell.
      let wi = -1;
      if (lits[clause.watch[0]].cell === cell) wi = 0;
      else if (lits[clause.watch[1]].cell === cell) wi = 1;
      else continue;
      const lit = lits[clause.watch[wi]];
      if (lit.val !== value) continue; // literal false: clause satisfied
      // Literal became true: try to move the watch.
      const other = lits[clause.watch[1 - wi]];
      let moved = false;
      for (let k = 0; k < lits.length; k++) {
        if (k === clause.watch[0] || k === clause.watch[1]) continue;
        const cand = lits[k];
        const gv = this.grid[cand.cell];
        if (gv === UNKNOWN || gv !== cand.val) {
          // Move watch to cand.
          clause.watch[wi] = k;
          this.addWatch(cand.cell, cid);
          list.splice(li, 1);
          li--;
          moved = true;
          break;
        }
      }
      if (moved) continue;
      // No replacement: clause is unit or conflicting.
      const ogv = this.grid[other.cell];
      if (ogv !== UNKNOWN && ogv !== other.val) continue; // satisfied
      if (ogv === UNKNOWN) {
        // Unit: force other to its opposite value.
        const antecedents = [];
        for (let k = 0; k < lits.length; k++) {
          if (k === clause.watch[1 - wi]) continue;
          antecedents.push(this.posInTrail[lits[k].cell]);
        }
        clause.act += 1;
        this.assign(other.cell, other.val === FILLED ? EMPTY : FILLED, antecedents);
      } else {
        clause.act += 1;
        return cid; // all literals true: conflict
      }
    }
    return -1;
  }

  addWatch(cell, cid) {
    let list = this.watchers.get(cell);
    if (!list) {
      list = [];
      this.watchers.set(cell, list);
    }
    list.push(cid);
  }

  // Process clause watches for all unprocessed trail assignments, seeding
  // their lines. Returns a conflict clause id or -1.
  processWatchQueue() {
    while (this.watchHead < this.trail.length) {
      const a = this.trail[this.watchHead++];
      const conflictCid = this.processWatches(a.cell, a.value);
      this.seedLines(a.cell);
      if (conflictCid >= 0) return conflictCid;
    }
    return -1;
  }

  // Propagate: clause watches + line DP to a fixed point. Returns a conflict
  // descriptor {kind:'line', isRow, idx} | {kind:'clause', cid} or null.
  propagate() {
    const H = this.H;
    for (;;) {
      const conflictCid = this.processWatchQueue();
      if (conflictCid >= 0) return { kind: 'clause', cid: conflictCid };
      if (this.lineQueueHead >= this.lineQueue.length) {
        this.lineQueue.length = 0;
        this.lineQueueHead = 0;
        return null;
      }
      const id = this.lineQueue[this.lineQueueHead++];
      this.lineInQueue[id] = 0;
      const isRow = id < H;
      const lineIdx = isRow ? id : id - H;
      const n = this.extract(isRow, lineIdx);
      const ok = this.solveLineCached(isRow, lineIdx, n);
      if (!ok) return { kind: 'line', isRow, idx: lineIdx };
      if (this.forced.length > 0) {
        const antecedents = this.lineAntecedents(isRow, lineIdx);
        for (let i = 0; i < this.forced.length; i += 2) {
          const pos = this.forced[i];
          const val = this.forced[i + 1];
          const ci = isRow ? this.rowCells[lineIdx][pos] : this.colCells[lineIdx][pos];
          if (this.grid[ci] === UNKNOWN) {
            this.assign(ci, val, antecedents);
          } else if (this.grid[ci] !== val) {
            return { kind: 'line', isRow, idx: lineIdx };
          }
        }
      }
    }
  }

  seedAllLines() {
    for (let r = 0; r < this.H; r++) {
      this.lineInQueue[r] = 1;
      this.lineQueue.push(r);
    }
    for (let c = 0; c < this.W; c++) {
      this.lineInQueue[this.H + c] = 1;
      this.lineQueue.push(this.H + c);
    }
  }

  // Boolean line solve with a content-keyed result cache (backjumping
  // restores earlier line contents constantly).
  solveLineCached(isRow, lineIdx, n) {
    let key = (isRow ? 'r' : 'c') + lineIdx + ':';
    for (let i = 0; i < n; i++) key += this.lineBuf[i];
    const hit = solveCache.get(key);
    if (hit) {
      work += n * 2;
      if (work > workLimit) throw new BudgetExceeded();
      this.forced.length = 0;
      for (const x of hit.forced) this.forced.push(x);
      return hit.ok;
    }
    const clue = isRow ? this.rowClues[lineIdx] : this.colClues[lineIdx];
    const ok = solveLine(clue, this.lineBuf, n, this.forced, false);
    if (solveCache.size > 40000) solveCache.clear();
    solveCache.set(key, { ok, forced: this.forced.slice() });
    return ok;
  }

  lineCounts(isRow, lineIdx) {
    const n = this.extract(isRow, lineIdx);
    // Cache by exact line content: backjumping restores earlier contents,
    // which a version stamp would miss.
    let key = (isRow ? 'r' : 'c') + lineIdx + ':';
    for (let i = 0; i < n; i++) key += this.lineBuf[i];
    const hit = countCache.get(key);
    if (hit) return hit;
    const clue = isRow ? this.rowClues[lineIdx] : this.colClues[lineIdx];
    const res = solveLine(clue, this.lineBuf, n, this.forced, true);
    if (countCache.size > 60000) countCache.clear();
    countCache.set(key, res);
    return res;
  }

  unknownCount() {
    return this.N - this.trail.length;
  }

  // Drop literals of learnedIdx that are implied by the rest of the clause
  // (every implication path from the literal reaches another clause literal
  // or level 0). keepIdx literals are never dropped.
  minimizeClause(learnedIdx, keepIdx) {
    if (learnedIdx.length === 0) return learnedIdx;
    if (!this.seenMin) this.seenMin = new Uint8Array(this.N);
    const seenMin = this.seenMin;
    const clauseLevels = new Set();
    for (const ti of learnedIdx) {
      seenMin[this.trail[ti].cell] = 1;
      clauseLevels.add(this.trail[ti].level);
    }
    for (const ti of keepIdx) {
      seenMin[this.trail[ti].cell] = 1;
      clauseLevels.add(this.trail[ti].level);
    }
    const result = [];
    const stack = [];
    const visited = [];
    for (const ti of learnedIdx) {
      const a = this.trail[ti];
      let redundant = false;
      if (a.antecedents && a.level > 0) {
        redundant = true;
        stack.length = 0;
        visited.length = 0;
        for (const bi of a.antecedents) stack.push(bi);
        while (stack.length > 0 && redundant) {
          const b = this.trail[stack.pop()];
          if (seenMin[b.cell]) continue;
          if (b.level === 0) continue;
          if (!b.antecedents || !clauseLevels.has(b.level)) {
            redundant = false;
            break;
          }
          seenMin[b.cell] = 2;
          visited.push(b.cell);
          for (const bi of b.antecedents) stack.push(bi);
        }
        for (const c of visited) seenMin[c] = 0;
        work += 20 + visited.length * 5;
        if (work > workLimit) throw new BudgetExceeded();
      }
      if (redundant) {
        seenMin[a.cell] = 0;
      } else {
        result.push(ti);
      }
    }
    for (const ti of learnedIdx) seenMin[this.trail[ti].cell] = 0;
    for (const ti of keepIdx) seenMin[this.trail[ti].cell] = 0;
    return result;
  }

  // Conflict analysis with multiple decisions per level (placement
  // decisions). Resolves away every non-decision assignment at the current
  // level; the learned clause keeps the current-level decisions the
  // conflict depends on plus all lower-level literals reached. When
  // exactly one decision remains, the clause is asserting.
  // Returns {lits, backjumpLevel, asserting, uipCell, uipVal, lbd} or null
  // for a level-0 conflict.
  analyze(conflictLits) {
    const seen = this.seen;
    const marked = [];
    const learnedIdx = [];
    let pathC = 0;
    for (const ti of conflictLits) {
      const a = this.trail[ti];
      if (seen[a.cell]) continue;
      seen[a.cell] = 1;
      marked.push(a.cell);
      this.bump(a.cell);
      if (a.level === this.level) pathC++;
      else learnedIdx.push(ti);
    }
    if (pathC === 0) {
      for (const c of marked) seen[c] = 0;
      return null;
    }
    const decisionsKept = [];
    let i = this.trail.length - 1;
    while (pathC > 0) {
      const a = this.trail[i];
      i--;
      if (!seen[a.cell]) continue;
      seen[a.cell] = 0;
      pathC--;
      if (a.antecedents === null) {
        decisionsKept.push(this.posInTrail[a.cell]);
        continue;
      }
      for (const bi of a.antecedents) {
        const b = this.trail[bi];
        if (seen[b.cell]) continue;
        seen[b.cell] = 1;
        marked.push(b.cell);
        this.bump(b.cell);
        if (b.level === this.level) pathC++;
        else learnedIdx.push(bi);
      }
    }
    for (const c of marked) seen[c] = 0;
    // Recursive clause minimization: drop lower-level literals whose
    // implication paths all lead back into the clause.
    const minimized = this.minimizeClause(learnedIdx, decisionsKept);
    const clauseIdx = minimized.concat(decisionsKept);
    const lits = clauseIdx.map((ti) => ({ cell: this.trail[ti].cell, val: this.trail[ti].value }));
    let backjumpLevel = 0;
    const levelsSeen = new Set();
    for (const ti of clauseIdx) {
      const lv = this.trail[ti].level;
      levelsSeen.add(lv);
      if (lv < this.level && lv > backjumpLevel) backjumpLevel = lv;
    }
    this.bumpInc *= BUMP_FACTOR;
    const asserting = decisionsKept.length === 1;
    const uip = asserting ? this.trail[decisionsKept[0]] : null;
    return {
      lits,
      backjumpLevel,
      asserting,
      uipCell: uip ? uip.cell : -1,
      uipVal: uip ? uip.value : -1,
      lbd: levelsSeen.size,
    };
  }

  addClause(lits, lbd) {
    const cid = this.clauses.length;
    // Watch the last literal (the UIP's, asserted after backjump) and the
    // literal with the highest level among the rest.
    let watchB = 0;
    let bestLevel = -1;
    for (let k = 0; k < lits.length - 1; k++) {
      const lv = this.trail[this.posInTrail[lits[k].cell]].level;
      if (lv > bestLevel) {
        bestLevel = lv;
        watchB = k;
      }
    }
    const clause = { lits, watch: [lits.length - 1, watchB], act: 0, deleted: false, lbd };
    this.clauses.push(clause);
    this.addWatch(lits[clause.watch[0]].cell, cid);
    if (lits.length > 1) this.addWatch(lits[clause.watch[1]].cell, cid);
    return cid;
  }

  reduceClauses() {
    const alive = this.clauses.filter((c) => !c.deleted);
    if (alive.length < 8000) return;
    alive.sort((a, b) => (a.lbd - b.lbd) || (b.act - a.act));
    const keep = Math.floor(alive.length / 2);
    for (let i = keep; i < alive.length; i++) {
      if (alive[i].lits.length > 2 && alive[i].lbd > 2) alive[i].deleted = true;
    }
    for (const c of alive) c.act *= 0.5;
    // Rebuild watch lists without deleted clauses.
    this.watchers = new Map();
    for (let cid = 0; cid < this.clauses.length; cid++) {
      const clause = this.clauses[cid];
      if (clause.deleted) continue;
      this.addWatch(clause.lits[clause.watch[0]].cell, cid);
      if (clause.lits.length > 1) this.addWatch(clause.lits[clause.watch[1]].cell, cid);
    }
  }

  // Resolve a probe conflict to pre-probe trail literals plus the probe
  // (placement) literals it depends on.
  resolveProbeConflict(conflict, probeStart) {
    let conflictLits;
    if (conflict.kind === 'line') {
      conflictLits = this.lineAntecedents(conflict.isRow, conflict.idx);
    } else {
      conflictLits = this.clauses[conflict.cid].lits.map((l) => this.posInTrail[l.cell]);
    }
    const seen = this.seen;
    const marked = [];
    const reasonIdx = [];
    const placementLits = [];
    const stack = [...conflictLits];
    while (stack.length > 0) {
      const ti = stack.pop();
      const a = this.trail[ti];
      if (seen[a.cell]) continue;
      seen[a.cell] = 1;
      marked.push(a.cell);
      this.bump(a.cell);
      if (ti < probeStart) {
        reasonIdx.push(ti);
      } else if (a.antecedents) {
        for (const bi of a.antecedents) stack.push(bi);
      } else {
        placementLits.push({ cell: a.cell, val: a.value });
      }
    }
    for (const c of marked) seen[c] = 0;
    return { reasonIdx, placementLits };
  }

  // Add a probe nogood clause: not all of (placementLits + reason lits)
  // may hold. Watches two placement literals when possible.
  addProbeClause(placementLits, reasonIdx) {
    const lits = placementLits.concat(
      reasonIdx.map((ti) => ({ cell: this.trail[ti].cell, val: this.trail[ti].value })),
    );
    if (lits.length < 2) return;
    const cid = this.clauses.length;
    const levels = new Set(reasonIdx.map((ti) => this.trail[ti].level));
    levels.add(this.level + 1);
    const clause = { lits, watch: [0, 1], act: 0, deleted: false, lbd: levels.size };
    this.clauses.push(clause);
    this.addWatch(lits[0].cell, cid);
    this.addWatch(lits[1].cell, cid);
  }

  // Placement probing on the most constrained line. When the line has
  // few placements (<=256) all are probed: dead ones yield nogoods and
  // cells common to all survivors are implied. Otherwise the 64
  // best-evidence placements are probed for nogoods and decision guidance.
  // Returns {conflictLits} if every placement is dead, {implied:true} if
  // implications were assigned, {suggestion:{cell,val}}, or null.
  placementProbe(allowSubset, restrictLines = null) {
    const { W, H } = this;
    let bestLine = null;
    const rowCounts = new Map();
    const colCounts = new Map();
    for (let r = 0; r < H; r++) {
      if (this.rowUnk[r] === 0) continue;
      if (restrictLines && !restrictLines.has(r)) continue;
      const lc = this.lineCounts(true, r);
      if (lc) {
        rowCounts.set(r, lc);
        if (!bestLine || lc.total < bestLine.total) bestLine = { isRow: true, idx: r, total: lc.total, counts: lc };
      }
    }
    for (let c = 0; c < W; c++) {
      if (this.colUnk[c] === 0) continue;
      if (restrictLines && !restrictLines.has(H + c)) continue;
      const lc = this.lineCounts(false, c);
      if (lc) {
        colCounts.set(c, lc);
        if (!bestLine || lc.total < bestLine.total) bestLine = { isRow: false, idx: c, total: lc.total, counts: lc };
      }
    }
    if (!bestLine || bestLine.total < 2 || bestLine.total > 4096) return null;
    if (bestLine.total > 256 && !allowSubset) return null;
    const { isRow, idx, counts } = bestLine;
    const cells = isRow ? this.rowCells[idx] : this.colCells[idx];
    const clue = isRow ? this.rowClues[idx] : this.colClues[idx];
    const n = this.extract(isRow, idx);
    let placements = enumeratePlacements(clue, this.lineBuf, n, counts.starts, 4096);
    if (placements.length === 0) return null;
    const fullProbe = bestLine.total <= 256;
    let otherPlacements = [];
    if (!fullProbe) {
      // Rank by perpendicular evidence, keep the best 64.
      const scored = placements.map((p) => {
        let score = 0;
        for (let i = 0; i < p.length; i += 2) {
          const ci = cells[p[i]];
          const perp = isRow ? colCounts.get(p[i]) : rowCounts.get(p[i]);
          if (perp && perp.total > 0) {
            const f = perp.filledCount[isRow ? (ci / W) | 0 : ci % W] / perp.total;
            score += Math.log((p[i + 1] === FILLED ? f : 1 - f) + 1e-9);
          }
        }
        return { p, score };
      });
      scored.sort((a, b) => b.score - a.score);
      placements = scored.slice(0, 64).map((s) => s.p);
      otherPlacements = scored.slice(64).map((s) => s.p);
    }
    const lineKnowns = this.lineAntecedents(isRow, idx);
    const savedLevel = this.level;
    const survivors = [];
    const dead = [];
    for (const p of placements) {
      const probeStart = this.trail.length;
      this.level++;
      for (let i = 0; i < p.length; i += 2) this.assign(cells[p[i]], p[i + 1], null);
      const conflict = this.propagate();
      if (conflict) {
        const res = this.resolveProbeConflict(conflict, probeStart);
        dead.push({ placement: p, reasonIdx: res.reasonIdx, placementLits: res.placementLits });
      } else {
        survivors.push({ placement: p, unk: this.unknownCount() });
      }
      this.backjump(savedLevel);
    }
    if (fullProbe && survivors.length === 0) {
      const all = new Set(lineKnowns);
      for (const d of dead) for (const ti of d.reasonIdx) all.add(ti);
      return { conflictLits: [...all], subset: false, survivors: [], branch: { isRow, idx, cells }, otherPlacements };
    }
    let implied = false;
    for (const d of dead) {
      if (d.placementLits.length === 1) {
        const pl = d.placementLits[0];
        if (this.grid[pl.cell] === UNKNOWN) {
          this.assign(pl.cell, pl.val === FILLED ? EMPTY : FILLED, d.reasonIdx);
          implied = true;
        }
      } else if (d.placementLits.length >= 2) {
        this.addProbeClause(d.placementLits, d.reasonIdx);
      }
    }
    if (fullProbe && survivors.length > 0) {
      // Cells where all survivors agree are implied.
      const first = survivors[0].placement;
      for (let i = 0; i < first.length; i += 2) {
        const pos = first[i];
        const val = first[i + 1];
        let agree = true;
        for (const s of survivors) {
          let found = false;
          for (let j = 0; j < s.placement.length; j += 2) {
            if (s.placement[j] === pos) {
              found = s.placement[j + 1] === val;
              break;
            }
          }
          if (!found) {
            agree = false;
            break;
          }
        }
        if (!agree) continue;
        const ci = cells[pos];
        if (this.grid[ci] !== UNKNOWN) continue;
        const reasonSet = new Set(lineKnowns);
        for (const d of dead) {
          let pval = -1;
          for (let j = 0; j < d.placement.length; j += 2) {
            if (d.placement[j] === pos) {
              pval = d.placement[j + 1];
              break;
            }
          }
          if (pval !== val) for (const ti of d.reasonIdx) reasonSet.add(ti);
        }
        this.assign(ci, val, [...reasonSet]);
        implied = true;
      }
    }
    if (implied) return { implied: true, subset: !fullProbe, survivors, branch: { isRow, idx, cells }, otherPlacements };
    if (survivors.length > 0) {
      survivors.sort((a, b) => a.unk - b.unk);
      const best = survivors[0].placement;
      let bestCell = -1;
      let bestVal = EMPTY;
      let bestAct = -1;
      for (let i = 0; i < best.length; i += 2) {
        const ci = cells[best[i]];
        if (this.grid[ci] !== UNKNOWN) continue;
        const act = this.activity[ci];
        if (act > bestAct) {
          bestAct = act;
          bestCell = ci;
          bestVal = best[i + 1];
        }
      }
      if (bestCell >= 0) return { suggestion: { cell: bestCell, val: bestVal }, subset: !fullProbe, survivors, branch: { isRow, idx, cells }, otherPlacements };
    }
    return { survivors, branch: { isRow, idx, cells }, otherPlacements, subset: !fullProbe };
  }

  // Decide one cell per level. Mode 'plan': follow the best placement of
  // the most constrained line (cells ordered by evidence gap). Mode
  // 'vsids': highest-activity unknown cell, saved phase. Mode 'lineact':
  // most constrained line, its highest-activity cell, placement value.
  // VSIDS decision: highest-activity unknown cell (small random
  // tie-break), value from the target phase (deepest trail snapshot),
  // falling back to the saved phase.
  decide() {
    let bestCell = -1;
    let bestAct = -1;
    for (let ci = 0; ci < this.N; ci++) {
      if (this.grid[ci] !== UNKNOWN) continue;
      const act = this.activity[ci] * (0.95 + 0.1 * this.rng());
      if (act > bestAct) {
        bestAct = act;
        bestCell = ci;
      }
    }
    const value = this.targetPhase ? this.targetPhase[bestCell] : this.phase[bestCell];
    this.level++;
    this.assign(bestCell, value, null);
  }

  // Initialize phases from root marginals.
  initPhases() {
    const { W, H } = this;
    const rowFrac = new Float64Array(this.N);
    const colFrac = new Float64Array(this.N);
    for (let r = 0; r < H; r++) {
      const lc = this.lineCounts(true, r);
      if (!lc || lc.total === 0) continue;
      for (let c = 0; c < W; c++) rowFrac[r * W + c] = lc.filledCount[c] / lc.total;
    }
    for (let c = 0; c < W; c++) {
      const lc = this.lineCounts(false, c);
      if (!lc || lc.total === 0) continue;
      for (let r = 0; r < H; r++) colFrac[r * W + c] = lc.filledCount[r] / lc.total;
    }
    for (let ci = 0; ci < this.N; ci++) {
      this.phase[ci] = rowFrac[ci] + colFrac[ci] >= 1 ? FILLED : EMPTY;
    }
  }

  // Learn from a conflict set: analyze, add the clause, backjump, assert.
  // Returns the clause LBD, or -1 when the conflict is at level 0 (UNSAT).
  learnFromConflict(conflictLits) {
    if (this.level === 0) return -1;
    let analysis = this.analyze(conflictLits);
    if (!analysis) {
      // Conflict involves no current-level literal (possible from probing):
      // backjump to its highest level and analyze there.
      let maxLevel = 0;
      for (const ti of conflictLits) {
        const lv = this.trail[ti].level;
        if (lv > maxLevel) maxLevel = lv;
      }
      if (maxLevel === 0) return -1;
      this.backjump(maxLevel);
      analysis = this.analyze(conflictLits);
      if (!analysis) return -1;
    }
    const { lits, backjumpLevel, asserting, uipCell, uipVal, lbd } = analysis;
    this.addClause(lits, lbd);
    this.backjump(backjumpLevel);
    if (asserting) {
      const antecedents = [];
      for (let k = 0; k < lits.length - 1; k++) antecedents.push(this.posInTrail[lits[k].cell]);
      this.assign(uipCell, uipVal === FILLED ? EMPTY : FILLED, antecedents);
    }
    if (this.conflicts % 2000 === 0) this.reduceClauses();
    return lbd;
  }

  solve(budget) {
    work = 0;
    workLimit = budget;
    this.probeWork = 0;
    try {
      this.seedAllLines();
      if (this.propagate()) return false;
      this.initPhases();
      let conflictsAtRestart = 0;
      let lbdGlobal = 0;
      let lbdRecent = 0;
      let lbdCount = 0;
      let restartIdx = 1;
      let restartLimit = 100 * lubySeq(restartIdx);
      let lastPlaceProbeConflicts = -100;
      const afterConflict = (lbd) => {
        if (this.conflicts % 2000 === 0) this.reduceClauses();
        const sinceRestart = this.conflicts - conflictsAtRestart;
        if (RESTART_MODE === 'luby') {
          if (sinceRestart >= restartLimit) {
            this.backjump(0);
            conflictsAtRestart = this.conflicts;
            restartIdx++;
            restartLimit = 100 * lubySeq(restartIdx);
          }
        } else {
          // Glucose-style adaptive restarts on LBD averages.
          lbdCount++;
          lbdGlobal += (lbd - lbdGlobal) / lbdCount;
          lbdRecent = lbdRecent === 0 ? lbd : lbdRecent * 0.95 + lbd * 0.05;
          if ((sinceRestart >= 50 && lbdRecent > 1.2 * lbdGlobal) || sinceRestart >= 5000) {
            this.backjump(0);
            conflictsAtRestart = this.conflicts;
            lbdRecent = 0;
          }
        }
      };
      for (;;) {
        const conflict = this.pendingConflict || this.propagate();
        this.pendingConflict = null;
        if (conflict) {
          this.conflicts++;
          if (this.onProgress && this.conflicts % 2000 === 0) this.onProgress(this);
          let conflictLits;
          if (conflict.kind === 'line') {
            conflictLits = this.lineAntecedents(conflict.isRow, conflict.idx);
          } else {
            const clause = this.clauses[conflict.cid];
            conflictLits = clause.lits.map((l) => this.posInTrail[l.cell]);
          }
          const lbd = this.learnFromConflict(conflictLits);
          if (lbd < 0) return false;
          afterConflict(lbd);
        } else {
          if (this.unknownCount() === 0) return true;
          if (
            this.conflicts - lastPlaceProbeConflicts >= 100 &&
            this.probeWork < workLimit * 0.5
          ) {
            lastPlaceProbeConflicts = this.conflicts;
            const w0 = work;
            const pr = this.placementProbe(true);
            this.probeWork += work - w0;
            if (pr && pr.conflictLits) {
              this.conflicts++;
              const lbd = this.learnFromConflict(pr.conflictLits);
              if (lbd < 0) return false;
              afterConflict(lbd);
              continue;
            }
            if (pr && pr.implied) { lastPlaceProbeConflicts = this.conflicts - 200; continue; }
            if (pr && pr.suggestion) {
              this.level++;
              this.assign(pr.suggestion.cell, pr.suggestion.val, null);
              continue;
            }
          }
          if (this.trail.length > this.maxTrailLen) {
            this.maxTrailLen = this.trail.length;
            if (!this.targetPhase) this.targetPhase = new Int8Array(this.phase);
            for (const a of this.trail) this.targetPhase[a.cell] = a.value;
          }
          this.decide();
        }
      }
    } catch (e) {
      if (e instanceof BudgetExceeded) return false;
      throw e;
    }
  }

  verify() {
    const { W, H, rowClues, colClues, grid } = this;
    const clueOf = (get, n) => {
      const out = [];
      let run = 0;
      for (let i = 0; i < n; i++) {
        if (get(i) === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let r = 0; r < H; r++) {
      if (!eq(clueOf((c) => grid[r * W + c], W), rowClues[r])) return false;
    }
    for (let c = 0; c < W; c++) {
      if (!eq(clueOf((r) => grid[r * W + c], H), colClues[c])) return false;
    }
    return true;
  }

  toText() {
    const { W, H, grid } = this;
    const lines = [];
    for (let r = 0; r < H; r++) {
      let line = '';
      for (let c = 0; c < W; c++) line += grid[r * W + c] === FILLED ? '#' : '.';
      lines.push(line);
    }
    return lines.join('\n') + '\n';
  }
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (line) => {
    const nums = line.trim().split(/\s+/).filter((x) => x !== '').map(Number);
    if (nums.length === 1 && nums[0] === 0) return [];
    return nums;
  };
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));
  return new Solver(width, height, rowClues, colClues);
}

function writeSolution(id, solver) {
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), solver.toText());
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  const solvers = new Map();
  for (const id of ids) {
    const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    const solver = parsePuzzle(text);
    solvers.set(id, solver);
    writeSolution(id, solver); // format-valid placeholder
  }
  // Solve cheapest (smallest grid) first. Small/mid grids may use almost
  // all remaining budget (reserving a slice for each later small grid);
  // large grids split what is left evenly.
  const order = [...ids].sort((a, b) => solvers.get(a).N - solvers.get(b).N);
  let remaining = TOTAL_WORK_BUDGET;
  order.forEach((id, i) => {
    const solver = solvers.get(id);
    let share;
    if (solver.N <= 2500) {
      let reserve = 0;
      for (let j = i + 1; j < order.length; j++) {
        if (solvers.get(order[j]).N <= 2500) reserve += 25_000_000;
      }
      share = Math.max(0, remaining - reserve);
    } else {
      share = Math.floor(remaining / (order.length - i));
    }
    const solved = solver.solve(share);
    remaining -= Math.min(share, work);
    if (solved && solver.verify()) {
      writeSolution(id, solver);
    } else {
      // Best effort: write the current grid (format-valid; unknowns '.').
      writeSolution(id, solver);
    }
  });
}

main();
