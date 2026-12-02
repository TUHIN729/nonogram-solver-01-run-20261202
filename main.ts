// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Design (written from scratch for this entry):
//   * Exact line solver: forward/backward dynamic programming over each row
//     and column. For every cell it decides whether it can be filled and
//     whether it can be empty in ANY placement consistent with the clue and
//     the cells already known, and fixes the cells that only have one option.
//   * Propagation: line solving is repeated over rows and columns, driven by
//     a dirty-line queue, until a fixed point or a contradiction.
//   * Search: when propagation stalls, branch on the line (row or column)
//     with the fewest consistent placements and try each placement in turn,
//     propagating after every guess (nested depth-first search). When a line
//     has too many placements to enumerate, fall back to branching on a
//     single undecided cell of that line. This nested search is what the
//     house baseline (line solving + at most 100 shallow, non-nested single
//     guesses) cannot do.
//   * Determinism: the search is bounded by a fixed NODE budget per puzzle,
//     never by the wall clock and never by randomness, so two executions
//     write identical bytes. If a puzzle exhausts its budget, the best grid
//     found so far is written in the required format (unknown cells empty).
//   * Time is budgeted by work, not by the clock: the node budget is sized
//     from the puzzle's cell count, small puzzles first, so the whole set
//     stays far inside the 60 s wall on a 1-CPU sandbox.
//
// Node 22 compatible, zero dependencies, plain JavaScript in a .ts file
// (erasable syntax only: no enums, namespaces or parameter properties).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell states.
const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

// Search tuning. ENUM_CAP bounds how many placements of one line we will
// enumerate for branching; NODE_BASE + NODE_PER_CELL bounds the depth-first
// search nodes spent on one puzzle (deterministic work budget).
const ENUM_CAP = 4096;
const NODE_BASE = 4000;
const NODE_PER_CELL = 12;
// WORK_BASE + WORK_PER_CELL bounds the probing work (counted in line solves)
// spent on one puzzle. Probing is the engine that cracks the big random
// puzzles: one cell tried both ways, and what both trials agree on is kept.
const WORK_BASE = 20000;
const WORK_PER_CELL = 150;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Line solver: DP over placements
// ---------------------------------------------------------------------------
//
// pref[i][j]  = the first j blocks fit inside cells [0, i), with every cell
//                after the last placed block (up to i-1) empty.
// suff[i][j]  = blocks j..k-1 fit inside cells [i, n), with every cell from
//                i up to the next placed block empty.
// A cell can be empty iff some split of the blocks around it is feasible;
// a cell can be filled iff some block can cover it with feasible blocks on
// both sides. Cells with only one option are fixed.

// Fill pref/suff boolean tables for one line. `line` is a Uint8Array of
// UNKNOWN/EMPTY/FILLED, `blocks` the clue. Returns { pref, suff, n, k } where
// pref/suff are flat (n+1) x (k+1) boolean arrays indexed [i*(k+1)+j].
// Fillability of any range is an O(1) prefix-sum lookup.
function lineTables(line, blocks) {
  const n = line.length;
  const k = blocks.length;
  const w = k + 1;
  const pref = new Uint8Array((n + 1) * w);
  const suff = new Uint8Array((n + 1) * w);
  // fillOk[i] = number of EMPTY cells among line[0..i).
  const fillOk = new Uint16Array(n + 1);
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] === EMPTY ? 1 : 0);
  const rangeFillable = (a, b) => fillOk[b] - fillOk[a] === 0;
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    const canEmpty = line[i - 1] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (canEmpty && pref[(i - 1) * w + j]) v = 1;
      if (j > 0) {
        const L = blocks[j - 1];
        if (i >= L) {
          let baseOk;
          if (i - L - 1 >= 0) baseOk = pref[(i - L - 1) * w + (j - 1)] === 1;
          else baseOk = j - 1 === 0;
          if (baseOk && (i - L === 0 || line[i - L - 1] !== FILLED) && rangeFillable(i - L, i)) v = 1;
        }
      }
      pref[i * w + j] = v;
    }
  }
  suff[n * w + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const canEmpty = line[i] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (canEmpty && suff[(i + 1) * w + j]) v = 1;
      if (j < k) {
        const L = blocks[j];
        if (i + L <= n && rangeFillable(i, i + L) && (i + L >= n || line[i + L] !== FILLED) && suff[Math.min(i + L + 1, n) * w + (j + 1)]) v = 1;
      }
      suff[i * w + j] = v;
    }
  }
  return { pref, suff, n, k, w, fillOk };
}

// Solve one line in place. Returns 0 = no change, 1 = changed, -1 =
// contradiction (no placement fits the known cells).
function solveLine(line, blocks) {
  const { pref, suff, n, k, w, fillOk } = lineTables(line, blocks);
  if (!pref[n * w + k]) return -1;
  const rangeFillable = (a, b) => fillOk[b] - fillOk[a] === 0;

  // filledPossible via a difference array: for each block j and each valid
  // start s, mark the range [s, s+L) as fillable.
  const diff = new Int16Array(n + 1);
  for (let j = 0; j < k; j++) {
    const L = blocks[j];
    for (let s = 0; s + L <= n; s++) {
      if (!pref[s * w + j]) continue;
      // Separator before the block: the cell just left of it must be
      // empty-able, or the previous block would run straight into this one.
      if (s > 0 && line[s - 1] === FILLED) continue;
      if (!rangeFillable(s, s + L)) continue;
      if (s + L < n && line[s + L] === FILLED) continue;
      if (!suff[Math.min(s + L + 1, n) * w + (j + 1)]) continue;
      diff[s]++;
      diff[s + L]--;
    }
  }
  let changed = 0;
  let cover = 0;
  for (let p = 0; p < n; p++) {
    cover += diff[p];
    if (line[p] !== UNKNOWN) continue;
    // Can cell p be empty? Split blocks j | rest around p.
    let emptyPossible = false;
    for (let j = 0; j <= k; j++) {
      if (pref[p * w + j] && suff[(p + 1) * w + j]) { emptyPossible = true; break; }
    }
    const filledPossible = cover > 0;
    if (!emptyPossible && !filledPossible) return -1;
    if (!emptyPossible) { line[p] = FILLED; changed = 1; }
    else if (!filledPossible) { line[p] = EMPTY; changed = 1; }
  }
  return changed;
}

// Full-table placement counter (used by the search to pick the branch line).
// Fillability of any range is an O(1) prefix-sum lookup.
function countPlacementsFull(line, blocks, cap) {
  const n = line.length;
  const k = blocks.length;
  const w = k + 1;
  const table = new Float64Array((n + 1) * w);
  const fillOk = new Uint16Array(n + 1);
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] === EMPTY ? 1 : 0);
  const rangeFillable = (a, b) => fillOk[b] - fillOk[a] === 0;
  table[0] = 1;
  for (let i = 1; i <= n; i++) {
    const canEmpty = line[i - 1] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (canEmpty) v += table[(i - 1) * w + j];
      if (j > 0) {
        const L = blocks[j - 1];
        if (i >= L) {
          let base = 0;
          if (i - L - 1 >= 0) base = table[(i - L - 1) * w + (j - 1)];
          else if (j - 1 === 0) base = 1;
          if (base > 0 && (i - L === 0 || line[i - L - 1] !== FILLED) && rangeFillable(i - L, i)) v += base;
        }
      }
      table[i * w + j] = v > cap ? cap + 1 : v;
    }
  }
  return table[n * w + k];
}

// Enumerate every placement of one line consistent with its known cells.
// Each placement is a Uint8Array of FILLED/EMPTY of the line's length.
// Stops after `cap` placements (returns what it found plus a flag).
function enumeratePlacements(line, blocks, cap) {
  const n = line.length;
  const k = blocks.length;
  const out = [];
  const cur = new Uint8Array(n).fill(EMPTY);
  let stopped = false;
  function rec(j, pos) {
    if (stopped) return;
    if (j === k) {
      // Remaining cells must be empty-able.
      for (let c = pos; c < n; c++) if (line[c] === FILLED) return;
      out.push(cur.slice());
      if (out.length >= cap) stopped = true;
      return;
    }
    const L = blocks[j];
    // Remaining blocks need at least sum(blocks[j..]) + (k-j-1) cells.
    let rest = 0;
    for (let t = j; t < k; t++) rest += blocks[t];
    rest += (k - j - 1);
    const lastStart = n - rest;
    for (let s = pos; s <= lastStart; s++) {
      // Cells [pos, s) must be empty-able.
      let ok = true;
      for (let c = pos; c < s; c++) if (line[c] === FILLED) { ok = false; break; }
      if (!ok) break; // A filled cell before s blocks every later start too.
      for (let c = s; c < s + L; c++) if (line[c] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + L < n && line[s + L] === FILLED) continue;
      for (let c = s; c < s + L; c++) cur[c] = FILLED;
      rec(j + 1, s + L + 1);
      for (let c = s; c < s + L; c++) cur[c] = EMPTY;
      if (stopped) return;
      // If the cell at s is filled, no later start can cover it: the block
      // must start at or before s, so stop the loop.
      if (line[s] === FILLED) break;
    }
  }
  rec(0, 0);
  return { placements: out, capped: stopped };
}

// ---------------------------------------------------------------------------
// Whole-grid propagation + search
// ---------------------------------------------------------------------------

class Solver {
  constructor(puzzle) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    this.grid = new Uint8Array(this.W * this.H); // UNKNOWN everywhere
    this.nodes = 0;
    this.nodeBudget = NODE_BASE + NODE_PER_CELL * this.W * this.H;
    // Deterministic work budget for probing, counted in line solves.
    this.work = 0;
    this.workBudget = WORK_BASE + WORK_PER_CELL * this.W * this.H;
    this.rowLine = new Uint8Array(this.W);
    this.colLine = new Uint8Array(this.H);
  }

  // Copy one row / column out of the grid into a scratch line.
  readRow(y, line) {
    const base = y * this.W;
    for (let x = 0; x < this.W; x++) line[x] = this.grid[base + x];
  }
  readCol(x, line) {
    for (let y = 0; y < this.H; y++) line[y] = this.grid[y * this.W + x];
  }
  writeRow(y, line) {
    const base = y * this.W;
    let changed = false;
    for (let x = 0; x < this.W; x++) {
      if (this.grid[base + x] === UNKNOWN && line[x] !== UNKNOWN) {
        this.grid[base + x] = line[x];
        changed = true;
      }
    }
    return changed;
  }
  writeCol(x, line) {
    let changed = false;
    for (let y = 0; y < this.H; y++) {
      if (this.grid[y * this.W + x] === UNKNOWN && line[y] !== UNKNOWN) {
        this.grid[y * this.W + x] = line[y];
        changed = true;
      }
    }
    return changed;
  }

  // Propagate to a fixed point. Returns false on contradiction.
  // `dirtyRows`/`dirtyCols` are queues of line indices to (re)check; when
  // null, every line is checked.
  propagate(dirtyRows, dirtyCols) {
    const rowQ = dirtyRows ? dirtyRows.slice() : [...Array(this.H).keys()];
    const colQ = dirtyCols ? dirtyCols.slice() : [...Array(this.W).keys()];
    const rowInQ = new Uint8Array(this.H);
    const colInQ = new Uint8Array(this.W);
    for (const y of rowQ) rowInQ[y] = 1;
    for (const x of colQ) colInQ[x] = 1;
    let ri = 0;
    let ci = 0;
    while (ri < rowQ.length || ci < colQ.length) {
      while (ri < rowQ.length) {
        const y = rowQ[ri++];
        rowInQ[y] = 0;
        this.readRow(y, this.rowLine);
        this.work++;
        const r = solveLine(this.rowLine, this.rows[y]);
        if (r < 0) return false;
        if (r > 0) {
          const changedCols = [];
          const base = y * this.W;
          for (let x = 0; x < this.W; x++) {
            if (this.grid[base + x] === UNKNOWN && this.rowLine[x] !== UNKNOWN) {
              this.grid[base + x] = this.rowLine[x];
              changedCols.push(x);
            }
          }
          for (const x of changedCols) {
            if (!colInQ[x]) { colInQ[x] = 1; colQ.push(x); }
          }
        }
      }
      while (ci < colQ.length) {
        const x = colQ[ci++];
        colInQ[x] = 0;
        this.readCol(x, this.colLine);
        this.work++;
        const r = solveLine(this.colLine, this.cols[x]);
        if (r < 0) return false;
        if (r > 0) {
          const changedRows = [];
          for (let y = 0; y < this.H; y++) {
            if (this.grid[y * this.W + x] === UNKNOWN && this.colLine[y] !== UNKNOWN) {
              this.grid[y * this.W + x] = this.colLine[y];
              changedRows.push(y);
            }
          }
          for (const y of changedRows) {
            if (!rowInQ[y]) { rowInQ[y] = 1; rowQ.push(y); }
          }
        }
      }
    }
    return true;
  }

  isSolved() {
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) return false;
    return true;
  }

  // Pick the undecided line with the fewest consistent placements.
  // Returns { isRow, index, count } or null when every line is decided.
  pickBranchLine() {
    let best = null;
    for (let y = 0; y < this.H; y++) {
      this.readRow(y, this.rowLine);
      let hasUnknown = false;
      for (let x = 0; x < this.W; x++) if (this.rowLine[x] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      const c = countPlacementsFull(this.rowLine, this.rows[y], ENUM_CAP);
      if (c === 0) return { isRow: true, index: y, count: 0 };
      if (!best || c < best.count) {
        best = { isRow: true, index: y, count: c };
        if (c === 2) { /* near-minimal; keep scanning for a 0/1 */ }
      }
    }
    for (let x = 0; x < this.W; x++) {
      this.readCol(x, this.colLine);
      let hasUnknown = false;
      for (let y = 0; y < this.H; y++) if (this.colLine[y] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      const c = countPlacementsFull(this.colLine, this.cols[x], ENUM_CAP);
      if (c === 0) return { isRow: false, index: x, count: 0 };
      if (!best || c < best.count) best = { isRow: false, index: x, count: c };
    }
    return best;
  }

  // Probing: for each unknown cell, try it filled and empty (each on a
  // copy, propagated to a fixed point). A value that contradicts is ruled
  // out, so the cell takes the other value and the surviving trial's whole
  // grid is adopted; cells both trials agree on are set whatever the cell
  // is. Passes repeat until a full pass moves nothing. Returns false on a
  // contradiction, true when stuck-but-consistent or solved. Bounded by the
  // deterministic work budget, never by the clock.
  probe() {
    let initialUnknown = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) initialUnknown++;
    let pass = 0;
    for (let moved = true; moved; ) {
      moved = false;
      pass++;
      if (this.isSolved()) return true;
      for (let cell = 0; cell < this.grid.length; cell++) {
        if (this.work >= this.workBudget) return true;
        if (this.grid[cell] !== UNKNOWN) continue;
        const y = Math.floor(cell / this.W);
        const x = cell % this.W;
        const saved = this.grid.slice();
        // Trial: filled.
        this.grid[cell] = FILLED;
        const okF = this.propagate([y], [x]);
        const gridF = okF ? this.grid.slice() : null;
        this.grid.set(saved);
        // Trial: empty.
        this.grid[cell] = EMPTY;
        const okE = this.propagate([y], [x]);
        const gridE = okE ? this.grid.slice() : null;
        this.grid.set(saved);
        if (!okF && !okE) return false;
        if (okF && this.isFull(gridF)) {
          this.grid.set(gridF);
          return true;
        }
        if (okE && this.isFull(gridE)) {
          this.grid.set(gridE);
          return true;
        }
        if (!okF) {
          // Filled contradicts: the cell is empty, adopt the empty trial.
          this.grid.set(gridE);
          moved = true;
          continue;
        }
        if (!okE) {
          this.grid.set(gridF);
          moved = true;
          continue;
        }
        // Both trials consistent: keep every cell they agree on.
        let changed = false;
        for (let i = 0; i < this.grid.length; i++) {
          if (this.grid[i] === UNKNOWN && gridF[i] !== UNKNOWN && gridF[i] === gridE[i]) {
            this.grid[i] = gridF[i];
            changed = true;
          }
        }
        if (changed) {
          moved = true;
          if (!this.propagate(null, null)) return false;
          if (this.isSolved()) return true;
        }
      }
      // After the first full pass, if probing barely moved anything, it is
      // not going to crack this puzzle: stop and let the search fail fast
      // instead of burning the whole wall on useless trials. (On puzzles
      // probing does crack, the first pass determines most cells.)
      if (pass === 1) {
        let unknown = 0;
        for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) unknown++;
        if (initialUnknown - unknown < Math.max(10, initialUnknown * 0.01)) return true;
      }
    }
    return true;
  }

  isFull(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  // Depth-first search from the current (propagated) state.
  search() {
    if (this.isSolved()) return true;
    if (this.nodes >= this.nodeBudget) return false;
    const branch = this.pickBranchLine();
    if (!branch) return true; // No undecided line: solved.
    if (branch.count === 0) return false; // Contradiction found by counting.
    this.nodes++;

    const saved = this.grid.slice();
    if (branch.count <= ENUM_CAP) {
      // Branch on every placement of the most-constrained line.
      let line;
      let blocks;
      if (branch.isRow) {
        this.readRow(branch.index, this.rowLine);
        line = this.rowLine.slice();
        blocks = this.rows[branch.index];
      } else {
        this.readCol(branch.index, this.colLine);
        line = this.colLine.slice();
        blocks = this.cols[branch.index];
      }
      const { placements } = enumeratePlacements(line, blocks, ENUM_CAP);
      for (const p of placements) {
        // Count every placement trial toward the budget: a trial whose
        // propagation contradicts spawns no recursive search, so without
        // this the loop could try thousands of dead placements unbounded.
        if (this.nodes >= this.nodeBudget) { this.grid.set(saved); return false; }
        this.nodes++;
        this.grid.set(saved);
        if (branch.isRow) this.writeRow(branch.index, p);
        else this.writeCol(branch.index, p);
        const dirtyRows = branch.isRow ? [branch.index] : [...Array(this.H).keys()];
        const dirtyCols = branch.isRow ? [...Array(this.W).keys()] : [branch.index];
        if (this.propagate(dirtyRows, dirtyCols) && this.search()) return true;
        if (this.nodes >= this.nodeBudget) { this.grid.set(saved); return false; }
      }
      this.grid.set(saved);
      return false;
    }

    // Too many placements to enumerate: branch on one undecided cell of
    // the most-constrained line, filled first (planted density is ~1/2).
    let cell = -1;
    if (branch.isRow) {
      this.readRow(branch.index, this.rowLine);
      for (let x = 0; x < this.W; x++) {
        if (this.rowLine[x] === UNKNOWN) { cell = branch.index * this.W + x; break; }
      }
    } else {
      this.readCol(branch.index, this.colLine);
      for (let y = 0; y < this.H; y++) {
        if (this.colLine[y] === UNKNOWN) { cell = y * this.W + branch.index; break; }
      }
    }
    if (cell < 0) { this.grid.set(saved); return false; }
    for (const value of [FILLED, EMPTY]) {
      if (this.nodes >= this.nodeBudget) { this.grid.set(saved); return false; }
      this.nodes++;
      this.grid.set(saved);
      this.grid[cell] = value;
      const y = Math.floor(cell / this.W);
      const x = cell % this.W;
      if (this.propagate([y], [x]) && this.search()) return true;
      if (this.nodes >= this.nodeBudget) { this.grid.set(saved); return false; }
    }
    this.grid.set(saved);
    return false;
  }

  solve() {
    if (!this.propagate(null, null)) return false;
    if (!this.probe()) return false;
    // If probing left a huge remainder, the depth-first search cannot crack
    // it: cap the search to a small budget so the run fails fast instead of
    // burning the whole 60 s wall (a timed-out run scores nothing at all).
    // When probing cracked the puzzle down to a small remainder, the full
    // budget applies and the search finishes it.
    let unknown = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) unknown++;
    if (unknown > 1000) this.nodeBudget = 300;
    return this.search();
  }

  gridText() {
    const out = [];
    for (let y = 0; y < this.H; y++) {
      let s = '';
      const base = y * this.W;
      for (let x = 0; x < this.W; x++) {
        s += this.grid[base + x] === FILLED ? '#' : '.';
      }
      out.push(s);
    }
    return out.join('\n') + '\n';
  }
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set.
// ---------------------------------------------------------------------------

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(INPUT).sort();
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  solver.solve();
  // Always write a grid in the required format, solved or best-effort.
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), solver.gridText());
}
