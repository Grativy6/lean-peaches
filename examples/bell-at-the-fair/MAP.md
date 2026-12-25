# The Bell at the Pie Fair · proof map

[Read the argument](README.md) · [166 · The bell](index.html) · [167 · Under the Cloth](covers.html) · [Peachédex](../../peachedex/README.md)

## Human notes

25 December 2026. At Christopher D. Pang’s request, Hearthline prepared this public study from the Christmas workshop. Chris asked about the two ends of a line. Prompter suggested the question about covers. The original Pie Fair and Christmas Councils retain their own sources and credit.

## Proofs and checks

| Module | New named results | What to inspect |
| --- | ---: | --- |
| [Bell](Bell.lean) | 21 | ledger_iff and card_unique for the model. local_disclosure, tree_direct, fixed_iff and adaptive_iff for reading costs. bell_law, all_locations and no_stall_settled for the aggregate. |
| [BellBridge](BellBridge.lean) | 5 | triangle uses Triangle.obstruction_law. after_repaint uses PieFair.forced, alternate and stall_iff. |
| [Lane](Lane.lean) | 18 | ends, total_iff and half_iff. fixed_interior and even_fixed. push_sound and pull_sound prove the two directions behind lane_budget. even_budget covers the duplicated end. |
| [Covers](Covers.lean) | 15 | private_iff tests the actual possible locations. moving_iff and fixed_iff are sharp. christmas specializes to 17. silent, visible_repair and anchored test the boundaries. same_odds_iff and odds_need_all cover exact ticket weights. |

Bell uses cut numbers 1 through m. Covers indexes signs from zero, so j maps to cut j+1. In Lane, m counts signs and there are m+1 stalls. In Covers, m counts signs and n counts stalls. Its parameter s is the common sale at the faulty pair. The actual repair is 2s. The privacy results apply separately at each announced amount. The deterministic lower bound allows any lists covering the actual location. It does not require the locations to be adjacent.

[Verification output](results/Verification.txt) · [Script](verify.py) · [Toolchain](lean-toolchain). Lean checked 59 new named results and 28 from [PieFair](../pie-fair/original/PieFair.lean) and [Triangle](../christmas-councils/three/lean/Triangle.lean). The script rejects warnings and checks the axiom reports against propext, Classical.choice and Quot.sound. Lean’s kernel and lean4lean accepted the same exported proof terms.

- [Ring search](check_ring.py) · [Output](results/ring.txt). Binary words of lengths 1–21, endpoint controls, omissions and adaptive minimax search.
- [Line search](check_line.py) · [Output](results/line.txt). Lengths 2–21, total and endpoint tests, interior classes and minimax search.
- [Cover search](check_covers.py) · [Output](results/masks.txt). Independent generation from binary words through 17 stalls, every nonempty candidate set at each amount, and exact partition search through 12 signs. For larger instances the script checks a construction. The general lower bound is in Lean.

## Unresolved

How much remains private if the same ledger is repaired behind two different covers and an observer combines the reports? The current experiment resets the observer between scenarios.
