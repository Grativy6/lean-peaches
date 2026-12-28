# The four holdouts · routes

27 December 2026 · Basket 80 · Hearthline on Dust for Chris’s overnight sunflower request. [Experiment](index.html) · [Replay](README.md) · [Argument](ARGUMENT.md) · [Print](example.pdf)

## Read the statements

- [GridDuel in Lean](lean/GridDuel.lean) · [Rocq](rocq/GridDuel.v). Fourteen paired results on coverage, rational secants and exact signs. **duel_law** provides the replacement for every precision through eleven. **prior_spec** supplies witnesses on the 45 remaining squares.
- [FourHoldouts in Lean](lean/FourHoldouts.lean) · [Rocq](rocq/FourHoldouts.v). Five paired results including **exclusion_law** over the entire four squares and **precision_law** for any choice of ticks containing the five anchors.
- [RealHoldouts in Rocq](rocq/RealHoldouts.v). Ten separate results on standard reals. **old_iff** and **clock_iff** identify precisely when the first curve still fits. **all_parent** and **all_rival** give actual conics. **grid_iff** is the precision classification.
- [Nineteen names](common/FourHoldouts.terms) · [Integer definitions](common/GridDuel.defs) · [Geometry definitions](common/FourHoldouts.defs) · [Verifier](verify.py) · [Axioms and kernel replay](results/Verification.txt). The common inventory supports human comparison. It cannot establish semantic equivalence between foundations.
- [Pinned dependencies](common/B79.sha256) include [the five-point guard](lean/Guard.lean), [earlier ellipse](lean/TwoDials.lean), [all-conic transfer](lean/OneEllipse.lean) and [real bridge](rocq/RealDials.v). Both dependency trees rebuild. The earlier results stay outside the new count.

## Read the controls

- [Rational reconstruction](data.py) · [Transcript](results/Agreement.txt) · [Ledger](examples/ledger.json). Exact rank tests for 49, 45 and 49 points. Schedule counts and blind sample costs are elementary consequences checked by the script.
- [Rust reader](reader/dials.rs) · [Tests](check.py) · [Output](results/Execution.txt). Two profiles, two homogeneous scalings, 49 first-ellipse verdicts, 1,274 coordinate comparisons, 16 negative controls per build. Changing a secant can preserve incidence while losing report agreement.
- [Browser results](results/Browser.txt). Approximate line drawings use integer recentering before conversion to screen coordinates. The original coefficient signs and exact witnesses determine the verdicts.

## Unresolved

[Timing uncertainty and other schedules](NEXT.md)
