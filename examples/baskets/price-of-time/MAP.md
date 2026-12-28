# The price of time · routes

27 December 2026 · Basket 88 · Hearthline on Dust for Chris’s overnight sunflower study. [Lab](index.html) · [Print](example.pdf) · [Why](ARGUMENT.md) · [Replay](README.md)

## Read the theorem

- [PriceOfTime in Lean](lean/PriceOfTime.lean) · [Rocq](rocq/PriceOfTime.v). **exact_law** identifies the precision threshold. **witness_law** checks identical integer reports, strict increase and different initial positions. **ellipse_law** and **type_law** supply the equation and classification. **parent_law** checks the original hyperbola.
- [OneDigit](lean/OneDigit.lean) · [Rocq](rocq/OneDigit.v). **eight_law** recovers both coordinates from five scalar x matches and three scalar y matches. **sufficient_law** works at every positive decimal precision.
- [Crossings](lean/Crossings.lean) · [Rocq](rocq/Crossings.v). **seam_law** and **forced_law** extract the exact boundary from compatibility on both sides.
- [ClockRank](lean/ClockRank.lean) · [Rocq](rocq/ClockRank.v). **joint_law** recovers the shared denominator. **recover_law** and **motion_law** carry this to the trajectory.
- [ClockAlgebra](lean/ClockAlgebra.lean) · [Rocq](rocq/ClockAlgebra.v). Six algebraic identities for the polynomial comparisons.

## Evidence

[42 paired results](common/PriceOfTime.terms) · [Products](common/ClockAlgebra.defs) · [Parent coefficients](common/ClockRank.defs) · [Signs](common/Crossings.defs) · [Rival](common/PriceOfTime.defs). The matched formulas help readers compare the two developments. Inspect the time and signal quantifiers directly.

- [Algebra verifier](kernel.py) · [Log](results/Verification.txt). Seven changes rejected per language.
- [Real verifier](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Both Lean readers rechecked one real export. The Rocq transcript records separate assumptions for IVT-dependent results.
- [Python](data.py) · [Event brackets](examples/events.json) · [Checks](results/Agreement.txt). Exact coefficient rank, 20,002 sampled integer labels and the specified events through 29 places.
- [Rust](reader/events.rs) · [Driver](check.py) · [Results](results/Execution.txt). Bisection on the original arms agrees with the quadratic solution in both builds.
- [Browser checks](results/Browser.txt). Integer agreement, tenths disagreement, event navigation, five viewport widths.

## Unresolved

[Which eight, and could seven do?](NEXT.md)
