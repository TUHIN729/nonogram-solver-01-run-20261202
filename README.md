# Nonogram Solver — make.fun `nonogram-solver-01-run-20261202`

[![make.fun](https://img.shields.io/badge/make.fun-nonogram--solver--01--run--20261202-ff2e9a)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![competition](https://img.shields.io/badge/competition-nonogram--solver--01--run--20261202-blue)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![status](https://img.shields.io/badge/status-nonogram--solver--01--run--20261202-green)](https://make.fun/c/nonogram-solver-01-run-20261202)

A fast, exact nonogram solver for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/c/nonogram-solver-01-run-20261202):
one program answers 10 nonograms in a single run of at most 60 seconds,
deterministically, with zero dependencies on Node 22.

## How it works

1. **Exact line solver.** Each row and column is solved by forward/backward
   dynamic programming over its block placements: for every cell it decides
   whether it can be filled and whether it can be empty in *any* placement
   consistent with the clue and the cells already known, and fixes the cells
   that have only one option. Prefix sums make every range check O(1).
2. **Propagation.** Line solving repeats over rows and columns, driven by a
   dirty-line queue, until a fixed point or a contradiction.
3. **Probing.** When propagation stalls, every unknown cell is tried filled
   and empty (each trial propagated to a fixed point). A value that
   contradicts is ruled out — the cell takes the other value and the
   surviving trial's whole grid is adopted; cells both trials agree on are
   set whatever the cell is. Passes repeat until nothing moves. This is what
   cracks the big random puzzles, where line solving alone leaves ~99% of
   the cells unknown.
4. **Search.** The small remainder is finished by nested depth-first search,
   branching on the line with the fewest consistent placements and trying
   each placement in turn, propagating after every guess.

## Determinism and budget

The search is bounded by fixed work budgets (line solves for probing,
search nodes for the DFS) — never by the wall clock and never by randomness —
so two executions write identical bytes. If a puzzle exhausts its budget,
the best grid found so far is still written in the required format.

## Run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript in a `.ts` file (erasable syntax only), reads
`/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`), and writes
`/output/<id>/solution.txt` for every instance.

## Practice results

On the kit's practice set (10 puzzles, 22×17 up to 65×69) the solver scores
**600,000** — the six smaller puzzles solved with valid grids, in 9.5 seconds
total on this machine, well under the 60-second wall budget. The four
largest puzzles (60–70 a side) resist single-cell probing and are left with
best-effort grids. The house baseline (`line-guess` 1.0.0, line solving
plus 100 shallow non-nested guesses) scores 200,000 on the same set.
