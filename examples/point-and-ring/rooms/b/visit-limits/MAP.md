# Which visit gets the third question? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Eighty](Eighty.lean)

**Checks and data**　[check.py](check.py) · [examples.py](examples.py) · [visits.py](visits.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Scope of verification

- [visits.py](visits.py) reuses only the original class, cutoff and question calculations from [plan.py](../batch-questions/plan.py). It computes the new capacities, places physical question cuts, and requires a complete reachable word of Boolean replies before continuing. The previous planner is unchanged.
- [check.py](check.py) independently enumerates partitions of the raw reports by all attainable question masks in 105 small games, using no spacing formula for the search. Across 12,600 ordered schedules the results matched. The constructive sweep covers all 10,301 distinct shapes occurring at totals and cutoffs through 400 with cutoff below total, for 12 schedules. It checks every underlying split for one representative input per shape whenever the planner reports feasibility. Infeasibility on larger cases relies on the mathematical upper bound.
- [examples.py](examples.py) checks the 27 menus in the worksheet and the 128-slot inverse table in the Lean file against the planner. It also checks 2,064 additional cases and the sharp capacities in the examples. [Authoritative run and hashes](../../EVIDENCE.md)
- [Eighty.lean](Eighty.lean) imports the [actual update formula](../later-bounds/PriceAfter.lean). All 80 original inputs return the original turn and the declared seven-question length pattern. The scalar bounds assume the geometric estimates in the paper proof. [Replay](../../replay.py) · [Driver](../../replay.py). Lean 4.33.1 compiled with warnings as errors. Leanchecker and Lean4Lean replayed both modules. The seven new results use at most the three standard axioms. The general recurrence is a hand proof.
- [Browser checks](../../EVIDENCE.md) ran all 80 paths in light mobile and dark desktop views. [Output](../../EVIDENCE.md)

The initial [exploratory run](../../EVIDENCE.md) started its visit-count table at one even when the cutoff already covered the whole group. Its cap 318 visit count is superseded. The zero-visit control and final checks start at zero. The planner’s input and output tests now include empty schedules. The final replay also uses an explicit module path so the two local check scripts cannot shadow one another.
