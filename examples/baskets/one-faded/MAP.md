# One faded change · map

[Read](README.md) · [Play](index.html) · [Proof](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang’s sunflower request. Local basket 93.

| Step | Lean | Rocq |
|---|---|---|
| Interpolation algebra · 6 | [Bump](lean/Bump.lean) | [Bump](rocq/Bump.v) |
| Finer times to inequalities · 4 | [FineWindows](lean/FineWindows.lean) | [FineWindows](rocq/FineWindows.v) |
| The four y-loss certificates · 5 | [OneAway](lean/OneAway.lean) | [OneAway](rocq/OneAway.v) |
| The nine-event design and precision price · 5 | [Survival](lean/Survival.lean) | [Survival](rocq/Survival.v) |
| Sharper slope estimates · 2 | [FineRates](lean/FineRates.lean) | [FineRates](rocq/FineRates.v) |
| A rival denominator with increasing coordinates · 6 | [NewClock](lean/NewClock.lean) | [NewClock](rocq/NewClock.v) |
| Fourth-point cancellation · 3 | [FourKnots](lean/FourKnots.lean) | [FourKnots](rocq/FourKnots.v) |
| The four-x obstruction · 3 | [FourByThree](lean/FourByThree.lean) | [FourByThree](rocq/FourByThree.v) |
| All lower bounds together · 5 | [OneFaded](lean/OneFaded.lean) | [OneFaded](rocq/OneFaded.v) |

Read `OneFaded.minimum_law` with `Survival.Safe` and `FourByThree.NeedFive`. The lower bound on x is expressed as failure of every cover by four available x thresholds. The bound on y requires every one of the four changes. The theorem exhibits two losses that defeat any design.

- [B92 pins](common/B92.sha256) cover 23 reused modules per language and the toolchain. [Inventory](common/OneFaded.terms) counts only 39 new pairs. Shared expressions cover [adjustments](common/Bump.defs), [samples](common/FineWindows.defs), [interpolants](common/NewClock.defs) and [four-point alignment](common/FourKnots.defs). Review across languages is still a human judgment.
- [Ring checks](kernel.py) · [Results](results/Verification.txt). Six identities and six rejected changes per language. [Real replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The Lean readers inspect one export per layer. Rocq rechecks separately. Seven real results in Rocq use classical excluded middle for arbitrary selection predicates.
- [Exact audit](data.py) · [Log](results/Agreement.txt). [Rust](reader/tilt.rs) · [Driver](check.py) · [Results](results/Execution.txt) · [Offline test](results/Browser.txt).

## Unresolved

[Other designs](NEXT.md)
