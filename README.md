[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/deepwhite001/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/deepwhite001/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

A nonogram (paint-by-numbers) solver written from scratch for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty. One program
(`main.ts`, Node 22, no dependencies) answers all 10 instances of a set in
a single run, writing `/output/<id>/solution.txt` for each.

## Method

- **Exact line solving** by forward/backward dynamic programming over block
  placements: every cell forced by all consistent placements of its row or
  column is fixed.
- **Constraint propagation** over rows and columns to a fixed point.
- **Backtracking search** that branches on whole-line placements of the
  candidate line with the fewest placements, falling back to single cells
  chosen by row+column placement marginals (the likelier value first).
- **Deterministic work budget**: the search is budgeted in line solves,
  never by the wall clock, so two executions write identical bytes.
  The budget is split evenly per instance, so one hard instance cannot
  starve the rest.
- **Bounded memory**: the grid is one `Int8Array`; search copies it per
  branch and never holds a queue of states, so peak memory stays around
  100 MB even on instances larger than the practice set (limit 512 MB).

## Local results (practice set)

Score **400,000 / 1,000,000** (instances i001–i004 solved; the house
baseline, line-guess 1.0.0, scores 200,000 on the same set). Full run takes
about 6 s locally, well inside the 60 s wall budget.

## Run locally

```sh
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT. See [LICENSE](LICENSE).
