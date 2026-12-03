# nonogram-solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/LJL06/nonogram-solver-02/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/LJL06/nonogram-solver-02/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Entry for make.fun's [nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty ("Build the best nonogram solver, 2 December 2026").

## Method (v2.1)

CDCL search over cell variables plus block-start (S) and prefix
(P: start <= s) variables in an order encoding, with a complete DP line
propagator run as lazy clause generation:

- **Propagation**: a forward/backward placement DP per line derives every
  forced cell, block-start bound, and forbidden start, each carrying a
  witness reason (the assigned cells that make the alternatives
  infeasible). DP results are cached by exact line content, witnesses are
  materialized lazily only when conflict analysis expands a reason, and
  DP reasons are shrunk to near-minimal subsets before learning.
- **Learning**: 1UIP conflict analysis over clause/DP reasons with
  recursive clause minimization; learnt clauses kept by LBD with activity
  tie-breaking; Glucose-style adaptive restarts.
- **Decisions**: VSIDS branching on P variables, phases from damped
  belief-propagation line marginals, then phase saving.
- **Probing**: candidate-count-budgeted single-literal probes at the root and at restarts,
  plus whole-placement probes of narrow lines — dead placements become
  learnt clauses and cells common to all surviving placements are probed
  in turn, turning survivors' agreement into level-0 implications.
- **Ordering**: large grids are attempted easiest-first by belief-propagation
  entropy of the root marginals, concentrating the budget on one grid at a time.
- **Budgeting**: deterministic work-unit budget (no clock reads in any
  decision), allocated smallest-grid-first with the remaining budget
  concentrated on one large grid at a time, so output is byte-identical
  across runs.

## I/O

`node /bot/main.ts` reads `/input/<id>/puzzle.txt` (`<width> <height>`, then
row clues, then column clues; `0` = empty clue) and writes
`/output/<id>/solution.txt` (one `#`/`.` row per line). A format-valid
placeholder is written for every instance before solving starts, and a
solution is only written after it verifies against every clue.

## Practice result

Official `grade-local` on the practice set (drand round 34439915):
**700,000** — instances i001–i006 and i008 solved (100,000 each), i007,
i009, i010 answered in format but unsolved within the work budget; about
36 s of the 60 s wall budget per execution; two executions reproduced
byte-for-byte. The house baseline (line-guess 1.0.0) scores 200,000 on
the same set. (v1 scored 600,000; v2's placement branching, reason
shrinking, and probing crack the first of the large tier.)

## License

MIT (see LICENSE).
