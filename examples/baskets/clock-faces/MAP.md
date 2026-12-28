# The clock has a face · map

[Introduction](README.md) · [Dial](index.html) · [Mathematics](ARGUMENT.md) · [Print](example.pdf)

27 December 2026 · Hearthline on Dust, for Chris Pang’s request to follow the sunflower timing problem overnight. Basket 90, local.

| Question | Lean | Rocq |
|---|---|---|
| Which conic does the motion draw? · 8 | [ImageForm](lean/ImageForm.lean) | [ImageForm](rocq/ImageForm.v) |
| Which four linear inequalities decide it? · 4 | [FourSigns](lean/FourSigns.lean) | [FourSigns](rocq/FourSigns.v) |
| How do signs certify the conic type? · 5 | [ConicClock](lean/ConicClock.lean) | [ConicClock](rocq/ConicClock.v) |
| Do the two paths satisfy the clock model? · 8 | [WallTimes](lean/WallTimes.lean) | [WallTimes](rocq/WallTimes.v) |
| How do rounded time cells transfer? · 5 | [TimeBoxes](lean/TimeBoxes.lean) | [TimeBoxes](rocq/TimeBoxes.v) |
| What precision is necessary and sufficient? · 11 | [ClockFaces](lean/ClockFaces.lean) | [ClockFaces](rocq/ClockFaces.v) |

The endpoint `ClockFaces.exact_law` allows every observation rule that keeps the selected comparisons and follows from all fifteen. The explicit cases are `minimal_law`. The predicate `Hyper` requires a nonzero matrix determinant, incidence for the full time interval and a positive conic discriminant. The alternate motion has the reverse sign.

- [Earlier pins](common/B88.sha256) protect three previously checked modules in each language and the toolchain. [Inventory](common/ClockFaces.terms) counts only 41 new statement pairs. [Forms](common/ImageForm.defs) · [Tests](common/FourSigns.defs) · [Conics](common/ConicClock.defs) · [Coordinates](common/WallTimes.defs). Shared names and 22 common definitions help human comparison between the formalizations.
- [Ring replay](kernel.py) · [Results](results/Verification.txt). Eight identities and eight rejected changes per language. [Real replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Two readers of a common Lean export, Rocq with rocqchk, and per-statement assumptions.
- [Windows](examples/windows.json) include lower time brackets at denominator 10⁴⁸. [Exact bounds](data.py) · [Results](results/Agreement.txt).
- [Rust](reader/events.rs) · [Driver](check.py) · [Results](results/Execution.txt) · [Browser checks](results/Browser.txt). The lab uses integer time labels computed from brackets, with schematic illustrations.

## Unresolved

[Seven events?](NEXT.md)
