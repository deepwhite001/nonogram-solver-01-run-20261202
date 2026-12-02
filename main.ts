// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Method, written from scratch: exact line solving by forward/backward
// dynamic programming over block placements, constraint propagation over
// rows and columns to a fixed point, then depth-first backtracking that
// branches on whole-line placements of the most constrained line (a
// placement fixes many cells at once, which is what makes the search
// move; single-cell branching is the fallback when a line has too many
// placements to enumerate).
// Deterministic: no clock, no randomness, no environment reads; the work
// budget is counted in line solves, so two executions write identical
// bytes. Memory: the grid is one Int8Array; search copies it per branch
// and never holds a queue of states, so peak memory stays far below the
// 512 MB limit even on instances larger than the practice set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

// Total work budget for the whole set, counted in line solves. Calibrated
// locally so the slowest practice run stays well inside the 60 s wall
// budget; the final set is drawn the same way as practice. The budget is
// split evenly per instance, so one hard instance cannot starve the rest:
// an instance that is nearly line-determined solves in a few hundred
// solves, while the random large ones need far more than any share, so a
// fair split loses nothing and keeps every instance tried.
const MAX_LINE_SOLVES = 400000;
const MAX_DEPTH = 1000;
// Branch on a line only when its placements number at most this many.
const MAX_PLACEMENTS = 300;

const DEBUG = process.env.MAKEFUN_DEBUG === '1';

function parseClue(line) {
  const t = (line || '').trim();
  if (t === '0' || t === '') return [];
  return t.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r]));
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function makeWorkspace(W, H) {
  const maxN = Math.max(W, H);
  return {
    W,
    H,
    A: new Uint8Array(64 * (maxN + 1)),
    B: new Uint8Array(64 * (maxN + 1)),
    diff: new Int32Array(maxN + 1),
    prefE: new Int32Array(maxN + 1),
    prefF: new Int32Array(maxN + 1),
    cells: new Int8Array(maxN),
    changed: new Int32Array(maxN),
    cnt: new Int32Array(64 * (maxN + 1)),
    mF: new Float64Array(64 * (maxN + 1)),
    mB: new Float64Array(64 * (maxN + 1)),
    marg: new Float64Array(maxN),
    margDiff: new Float64Array(maxN + 1),
    margR: new Float64Array(W * H),
    margC: new Float64Array(W * H),
    inQ: new Uint8Array(W + H),
    queue: [],
  };
}

// Fill the A/B placement-feasibility tables for one line. `cells` holds
// UNKNOWN/EMPTY/FILLED. Returns false when no placement fits the known
// cells. A[j][p]: first j blocks fit inside cells [0, p); B[j][p]:
// blocks j..k-1 fit inside cells [p, n).
function computeLineDP(cells, n, clues, ws) {
  const k = clues.length;
  const W = n + 1;
  const { A, B, prefE, prefF } = ws;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (cells[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (cells[i] === FILLED ? 1 : 0);
  }
  for (let p = 0; p <= n; p++) A[p] = prefF[p] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clues[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && cells[p - 1] !== FILLED && A[base + p - 1]) {
        v = 1;
      } else if (p >= L && prefE[p] - prefE[p - L] === 0) {
        if (j === 1) {
          if (A[p - L]) v = 1;
        } else if (p - L - 1 >= 0 && cells[p - L - 1] !== FILLED && A[prev + p - L - 1]) {
          v = 1;
        }
      }
      A[base + p] = v;
    }
  }
  if (!A[k * W + n]) return false;
  for (let p = 0; p <= n; p++) B[k * W + p] = prefF[n] - prefF[p] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = clues[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && cells[p] !== FILLED && B[base + p + 1]) {
        v = 1;
      } else if (p + L <= n && prefE[p + L] - prefE[p] === 0) {
        if (j === k - 1) {
          if (B[k * W + p + L]) v = 1;
        } else if (p + L < n && cells[p + L] !== FILLED && B[next + p + L + 1]) {
          v = 1;
        }
      }
      B[base + p] = v;
    }
  }
  return true;
}

// Solve one line exactly. `cells` (length n) is updated in place with
// every forced cell. Returns the number of cells changed (indices in
// ws.changed), or -1 on contradiction.
function solveLine(cells, n, clues, ws) {
  const k = clues.length;
  const W = n + 1;
  const { A, B, diff, prefE } = ws;
  let changed = 0;
  if (k === 0) {
    for (let i = 0; i < n; i++) {
      if (cells[i] === FILLED) return -1;
      if (cells[i] === UNKNOWN) {
        cells[i] = EMPTY;
        ws.changed[changed++] = i;
      }
    }
    return changed;
  }
  if (!computeLineDP(cells, n, clues, ws)) return -1;
  // Cells covered by at least one feasible placement of some block.
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const L = clues[j];
    const prevRow = j * W;
    const nextRow = (j + 1) * W;
    for (let s = 0; s + L <= n; s++) {
      if (prefE[s + L] - prefE[s] !== 0) continue;
      let pre;
      if (j === 0) {
        pre = A[s];
      } else {
        pre = s > 0 && cells[s - 1] !== FILLED && A[prevRow + s - 1] ? 1 : 0;
      }
      if (!pre) continue;
      let suf;
      if (j === k - 1) {
        suf = B[k * W + s + L];
      } else {
        suf = s + L < n && cells[s + L] !== FILLED && B[nextRow + s + L + 1] ? 1 : 0;
      }
      if (!suf) continue;
      diff[s]++;
      diff[s + L]--;
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    const canFill = run > 0;
    let canEmpty = false;
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (A[j * W + i] && B[j * W + i + 1]) {
          canEmpty = true;
          break;
        }
      }
    }
    if (cells[i] === UNKNOWN) {
      if (!canFill && !canEmpty) return -1;
      if (canFill && !canEmpty) {
        cells[i] = FILLED;
        ws.changed[changed++] = i;
      } else if (canEmpty && !canFill) {
        cells[i] = EMPTY;
        ws.changed[changed++] = i;
      }
    } else if (cells[i] === FILLED) {
      if (!canFill) return -1;
    } else if (!canEmpty) {
      return -1;
    }
  }
  return changed;
}

// Enumerate a line's placements consistent with its known cells, as arrays
// of block start positions. Returns null when there are more than `cap`
// (the caller then picks another line). The DP checks are necessary, not
// sufficient: a returned placement can still leave a FILLED-known cell
// uncovered, so the caller must check a placement against the known cells
// when it applies it.
function enumPlacements(cells, n, clues, ws, cap) {
  const k = clues.length;
  const W = n + 1;
  const { A, B, prefE } = ws;
  if (k === 0) return [[]];
  if (!computeLineDP(cells, n, clues, ws)) return [];
  const out = [];
  const starts = new Int32Array(k);
  function rec(j, minS) {
    if (out.length >= cap) return;
    if (j === k) {
      out.push(Array.from(starts));
      return;
    }
    const L = clues[j];
    for (let s = minS; s + L <= n; s++) {
      if (prefE[s + L] - prefE[s] !== 0) continue;
      let pre;
      if (j === 0) {
        pre = A[s];
      } else {
        pre = s > 0 && cells[s - 1] !== FILLED && A[j * W + s - 1] ? 1 : 0;
      }
      if (!pre) continue;
      let suf;
      if (j === k - 1) {
        suf = B[k * W + s + L];
      } else {
        suf = s + L < n && cells[s + L] !== FILLED && B[(j + 1) * W + s + L + 1] ? 1 : 0;
      }
      if (!suf) continue;
      starts[j] = s;
      rec(j + 1, s + L + 1);
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out.length >= cap ? null : out;
}

// Count a line's placements consistent with its known cells, capped: a
// return above `cap` means "more than cap". Same DP as computeLineDP,
// but counting placements instead of testing feasibility.
function countPlacements(cells, n, clues, ws, cap) {
  const k = clues.length;
  const W = n + 1;
  const { prefE, prefF, cnt } = ws;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (cells[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (cells[i] === FILLED ? 1 : 0);
  }
  if (k === 0) return prefF[n] === 0 ? 1 : 0;
  const LIM = cap + 1;
  for (let p = 0; p <= n; p++) cnt[p] = prefF[p] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clues[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && cells[p - 1] !== FILLED) v += cnt[base + p - 1];
      if (p >= L && prefE[p] - prefE[p - L] === 0) {
        if (j === 1) {
          v += cnt[p - L];
        } else if (p - L - 1 >= 0 && cells[p - L - 1] !== FILLED) {
          v += cnt[prev + p - L - 1];
        }
      }
      cnt[base + p] = v > LIM ? LIM : v;
    }
  }
  return cnt[k * W + n];
}

// Per-cell marginal P(filled) for one line, by forward/backward counting
// over placements (doubles; the ratio is what matters). Fills ws.marg and
// returns the placement count, or 0 when no placement fits the known cells.
function lineMarginals(cells, n, clues, ws) {
  const k = clues.length;
  const W = n + 1;
  const { prefE, prefF, mF, mB, marg, margDiff } = ws;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < n; i++) {
    prefE[i + 1] = prefE[i] + (cells[i] === EMPTY ? 1 : 0);
    prefF[i + 1] = prefF[i] + (cells[i] === FILLED ? 1 : 0);
  }
  if (k === 0) {
    for (let i = 0; i < n; i++) marg[i] = 0;
    return prefF[n] === 0 ? 1 : 0;
  }
  for (let p = 0; p <= n; p++) mF[p] = prefF[p] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clues[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let p = 0; p <= n; p++) {
      let v = 0;
      if (p > 0 && cells[p - 1] !== FILLED) v += mF[base + p - 1];
      if (p >= L && prefE[p] - prefE[p - L] === 0) {
        if (j === 1) {
          v += mF[p - L];
        } else if (p - L - 1 >= 0 && cells[p - L - 1] !== FILLED) {
          v += mF[prev + p - L - 1];
        }
      }
      mF[base + p] = v;
    }
  }
  const total = mF[k * W + n];
  if (total === 0) return 0;
  for (let p = 0; p <= n; p++) mB[k * W + p] = prefF[n] - prefF[p] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = clues[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let p = n; p >= 0; p--) {
      let v = 0;
      if (p < n && cells[p] !== FILLED) v += mB[base + p + 1];
      if (p + L <= n && prefE[p + L] - prefE[p] === 0) {
        if (j === k - 1) {
          v += mB[k * W + p + L];
        } else if (p + L < n && cells[p + L] !== FILLED) {
          v += mB[next + p + L + 1];
        }
      }
      mB[base + p] = v;
    }
  }
  margDiff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const L = clues[j];
    for (let s = 0; s + L <= n; s++) {
      if (prefE[s + L] - prefE[s] !== 0) continue;
      let pre;
      if (j === 0) {
        pre = mF[s];
      } else {
        pre = s > 0 && cells[s - 1] !== FILLED ? mF[j * W + s - 1] : 0;
      }
      if (pre === 0) continue;
      let suf;
      if (j === k - 1) {
        suf = mB[k * W + s + L];
      } else {
        suf = s + L < n && cells[s + L] !== FILLED ? mB[(j + 1) * W + s + L + 1] : 0;
      }
      if (suf === 0) continue;
      const w = (pre * suf) / total;
      margDiff[s] += w;
      margDiff[s + L] -= w;
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += margDiff[i];
    marg[i] = run;
  }
  return total;
}

// The unknown cell whose row+column marginals agree most strongly on one
// value, with that value. Returns null when a line is infeasible, or when
// the grid is solved. Marginals are the placement statistics of the clues
// the generator drew, so the most certain cell is the best guess.
function pickMarginalCell(grid, W, H, rowClues, colClues, ws) {
  const { margR, margC, cells, marg } = ws;
  for (let r = 0; r < H; r++) {
    for (let c = 0; c < W; c++) cells[c] = grid[r * W + c];
    if (lineMarginals(cells, W, rowClues[r], ws) === 0) return null;
    for (let c = 0; c < W; c++) margR[r * W + c] = marg[c];
  }
  for (let c = 0; c < W; c++) {
    for (let r = 0; r < H; r++) cells[r] = grid[r * W + c];
    if (lineMarginals(cells, H, colClues[c], ws) === 0) return null;
    for (let r = 0; r < H; r++) margC[r * W + c] = marg[r];
  }
  let bestPos = -1;
  let bestScore = -1;
  let bestVal = FILLED;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNKNOWN) continue;
    const s = (margR[i] + margC[i]) / 2;
    const certainty = Math.abs(s - 0.5);
    if (certainty > bestScore) {
      bestScore = certainty;
      bestPos = i;
      bestVal = s > 0.5 ? FILLED : EMPTY;
    }
  }
  if (bestPos < 0) return null;
  return { pos: bestPos, val: bestVal };
}

// The `m` lines with the fewest unknown cells, fewest first.
function topLines(grid, W, H, m) {
  const cands = [];
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === UNKNOWN) unk++;
    }
    if (unk > 0) cands.push({ isRow: true, idx: r, unk });
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === UNKNOWN) unk++;
    }
    if (unk > 0) cands.push({ isRow: false, idx: c, unk });
  }
  cands.sort((a, b) => a.unk - b.unk);
  return cands.slice(0, m);
}

// Propagate lines to a fixed point, starting from `seed` lines (null: all
// lines). Returns 0 (done), 1 (contradiction) or 2 (work budget out).
function propagate(grid, W, H, rowClues, colClues, ws, budget, seed) {
  const total = H + W;
  const inQ = ws.inQ;
  inQ.fill(0, 0, total);
  const queue = ws.queue;
  queue.length = 0;
  if (seed === null) {
    for (let i = 0; i < total; i++) {
      queue.push(i);
      inQ[i] = 1;
    }
  } else {
    for (const l of seed) {
      if (!inQ[l]) {
        queue.push(l);
        inQ[l] = 1;
      }
    }
  }
  let qi = 0;
  while (qi < queue.length) {
    const line = queue[qi++];
    inQ[line] = 0;
    const isRow = line < H;
    const n = isRow ? W : H;
    const clues = isRow ? rowClues[line] : colClues[line - H];
    const cells = ws.cells;
    if (isRow) {
      for (let c = 0; c < W; c++) cells[c] = grid[line * W + c];
    } else {
      const c = line - H;
      for (let r = 0; r < H; r++) cells[r] = grid[r * W + c];
    }
    if (budget.lineSolves >= budget.max) return 2;
    budget.lineSolves++;
    const ch = solveLine(cells, n, clues, ws);
    if (ch < 0) return 1;
    for (let t = 0; t < ch; t++) {
      const i = ws.changed[t];
      if (isRow) {
        grid[line * W + i] = cells[i];
        const col = H + i;
        if (!inQ[col]) {
          queue.push(col);
          inQ[col] = 1;
        }
      } else {
        const c = line - H;
        grid[i * W + c] = cells[i];
        if (!inQ[i]) {
          queue.push(i);
          inQ[i] = 1;
        }
      }
    }
  }
  return 0;
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return false;
  }
  return true;
}

// Depth-first search. Returns 0 (solved, grid filled), 1 (contradiction)
// or 2 (work budget exhausted; grid keeps its partial state).
function search(grid, W, H, rowClues, colClues, ws, budget, depth, seed) {
  let p = propagate(grid, W, H, rowClues, colClues, ws, budget, seed);
  if (p !== 0) return p;
  if (isSolved(grid)) return 0;
  if (depth >= MAX_DEPTH) return 2;
  const cands = topLines(grid, W, H, 5);
  if (cands.length === 0) return 0;
  // Branch on the candidate line with the fewest placements, so the
  // branching factor is as small as the puzzle allows.
  let best = null;
  for (const cand of cands) {
    const n = cand.isRow ? W : H;
    const clues = cand.isRow ? rowClues[cand.idx] : colClues[cand.idx];
    // A fresh array: the recursive search below reuses ws.cells, so the
    // line's cells must not alias the workspace.
    const cells = new Int8Array(n);
    if (cand.isRow) {
      for (let c = 0; c < W; c++) cells[c] = grid[cand.idx * W + c];
    } else {
      for (let r = 0; r < H; r++) cells[r] = grid[r * W + cand.idx];
    }
    const cnt = countPlacements(cells, n, clues, ws, MAX_PLACEMENTS);
    if (cnt === 0) return 1;
    if (cnt >= 2 && cnt <= MAX_PLACEMENTS) {
      const placements = enumPlacements(cells, n, clues, ws, MAX_PLACEMENTS);
      if (placements !== null && placements.length >= 2) {
        best = { cand, cells, placements };
        break;
      }
    }
  }
  if (best !== null) {
    const { cand: line, cells, placements } = best;
    const n = line.isRow ? W : H;
    const clues = line.isRow ? rowClues[line.idx] : colClues[line.idx];
    // Branch over whole-line placements.
    const seedLines = [line.isRow ? line.idx : H + line.idx];
    if (line.isRow) {
      for (let c = 0; c < W; c++) seedLines.push(H + c);
    } else {
      for (let r = 0; r < H; r++) seedLines.push(r);
    }
    for (const starts of placements) {
      const g2 = grid.slice();
      let ok = true;
      // Apply the placement: block cells FILLED, the rest EMPTY.
      const vals = new Int8Array(n);
      for (let j = 0; j < clues.length; j++) {
        for (let t = starts[j]; t < starts[j] + clues[j]; t++) vals[t] = FILLED;
      }
      for (let i = 0; i < n; i++) {
        const cur = cells[i];
        const v = vals[i] === FILLED ? FILLED : EMPTY;
        if (cur !== UNKNOWN && cur !== v) {
          ok = false;
          break;
        }
        if (line.isRow) g2[line.idx * W + i] = v;
        else g2[i * W + line.idx] = v;
      }
      if (!ok) continue;
      const r = search(g2, W, H, rowClues, colClues, ws, budget, depth + 1, seedLines);
      if (r === 0) {
        grid.set(g2);
        return 0;
      }
      if (r === 2) return 2;
    }
    return 1;
  }
  // Fallback: branch on a single cell. Near the top of the tree, use the
  // cell whose row+column marginals agree most strongly, trying its likelier
  // value first; deeper down, marginals cost more than they guide, so take
  // the first unknown cell of the most constrained line instead.
  let pos = -1;
  let val = FILLED;
  if (depth <= 8) {
    const pick = pickMarginalCell(grid, W, H, rowClues, colClues, ws);
    if (pick === null) return 1;
    pos = pick.pos;
    val = pick.val;
  } else {
    const first = cands[0];
    if (first.isRow) {
      for (let c = 0; c < W; c++) {
        if (grid[first.idx * W + c] === UNKNOWN) {
          pos = first.idx * W + c;
          break;
        }
      }
    } else {
      for (let r = 0; r < H; r++) {
        if (grid[r * W + first.idx] === UNKNOWN) {
          pos = r * W + first.idx;
          break;
        }
      }
    }
  }
  const order = val === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const g2 = grid.slice();
    g2[pos] = v;
    const r = search(g2, W, H, rowClues, colClues, ws, budget, depth + 1, [
      Math.floor(pos / W),
      H + (pos % W),
    ]);
    if (r === 0) {
      grid.set(g2);
      return 0;
    }
    if (r === 2) return 2;
  }
  return 1;
}

function gridText(grid, W, H) {
  const lines = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  try {
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    jobs.push({ id, ...puzzle });
  } catch {
    // No readable puzzle for this id: nothing to answer.
  }
}
// Smallest instances first, so the shared work budget reaches the large
// ones only after the small ones are done.
jobs.sort((a, b) => a.W * a.H - b.W * b.H);

const perJobMax = Math.ceil(MAX_LINE_SOLVES / Math.max(1, jobs.length));
for (const job of jobs) {
  const { W, H, rowClues, colClues } = job;
  const ws = makeWorkspace(W, H);
  const grid = new Int8Array(W * H);
  const budget = { lineSolves: 0, max: perJobMax };
  const res = search(grid, W, H, rowClues, colClues, ws, budget, 0, null);
  if (DEBUG) {
    console.error(`${job.id} ${W}x${H} result=${res} lineSolves=${budget.lineSolves}`);
  }
  mkdirSync(join(O, job.id), { recursive: true });
  writeFileSync(join(O, job.id, 'solution.txt'), gridText(grid, W, H));
}
