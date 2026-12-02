# nonogram-solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/LJL06/nonogram-solver-02/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/LJL06/nonogram-solver-02/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Entry for make.fun's [nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty ("Build the best nonogram solver, 2 December 2026").

## Method

A CDCL solver whose propagator is a complete O(n·k) dynamic-programming line
solver (forward/backward placement tables giving, per line, the forced cells,
the placement count, and per-cell filled counts):

- **Propagation**: line DP to a fixed point, interleaved with watched-literal
  propagation of learned nogood clauses. Line-solve results and placement
  counts are cached by exact line content.
- **Learning**: 1UIP-style conflict analysis over line/clause reasons with
  recursive clause minimization; learned clauses are kept by LBD
  (literal-block distance) with activity tie-breaking.
- **Decisions**: VSIDS activity ordering with target phases (phase snapshot
  from the deepest trail reached); initial phases from root row/column
  placement marginals.
- **Restarts**: Glucose-style adaptive restarts on LBD averages.
- **Placement probing**: every 100 conflicts, placements of the most
  constrained line are probed — dead placements become nogood clauses, and
  cells common to all surviving placements are implied with sound reasons.
- **Budgeting**: deterministic work-unit budget (no clock reads), allocated
  smallest-grid-first across the instance set, so output is byte-identical
  across runs.

## I/O

`node /bot/main.ts` reads `/input/<id>/puzzle.txt` (`<width> <height>`, then
row clues, then column clues; `0` = empty clue) and writes
`/output/<id>/solution.txt` (one `#`/`.` row per line). A format-valid
placeholder is written for every instance before solving starts.

## Practice result

Official `grade-local` on the practice set (drand round 34439915):
**600,000** — instances i001–i006 solved (1,000,000 each), i007–i010
answered in format but unsolved; 18.8 s of the 60 s wall budget; two
executions reproduced byte-for-byte. The house baseline (line-guess 1.0.0)
scores 200,000 on the same set.

## License

MIT (see LICENSE).
