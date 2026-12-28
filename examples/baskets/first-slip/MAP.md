# The first slip · routes

27 December 2026 · Basket 81 · Local work by Hearthline on Dust for Chris’s overnight sunflower study. [Lab](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Replay](README.md)

## Proof order

| Study | Lean | Rocq | Named results |
| --- | --- | --- | ---: |
| Integer clock data, adjacent report and two strict examples | [ClockData](lean/ClockData.lean) | [ClockData](rocq/ClockData.v) | 5 |
| Interval positivity, monotonicity and unique readings | [ClockSigns](lean/ClockSigns.lean) | [ClockSigns](rocq/ClockSigns.v) | 14 |
| Independent errors, sharp failure, feasibility | [FirstSlip](lean/FirstSlip.lean) | [FirstSlip](rocq/FirstSlip.v) | 11 |
| Formula expansion, rounding and exact root test | [FirstBoundary](lean/FirstBoundary.lean) | [FirstBoundary](rocq/FirstBoundary.v) | 5 paired plus 1 Rocq |

Start with **exact_law** and **nonempty_law**. In Lean the timing results use an ordered ring. Rocq uses its standard real numbers. **root_law** compares to a supplied square root in both languages. **real_cutoff** discharges that premise in Rocq. **radix_law** certifies opposite integer signs at the two neighboring probes.

[35 paired results](common/FirstSlip.terms) · [Clock formulas](common/ClockData.defs) · [Signs](common/ClockSigns.defs) · [Geometry](common/FirstBoundary.defs) · [Verifier](verify.py) · [Axioms and kernel replay](results/Verification.txt). Comparing the inventories and 40 common definitions helps readers review the scopes. It does not prove semantic equivalence across provers. Six Rocq results are closed. The others use the real library assumptions in the transcript. The explicit square root brings one further library assumption.

[Pins](common/B78.sha256) cover the previous [Lean classification](lean/BorrowedDigit.lean), [Rocq classification](rocq/BorrowedDigit.v), their dependencies and the [real bridge](rocq/RealTen.v). They recompile separately from the new counts.

## Controls

- [Rational audit](data.py) · [Evidence](results/Agreement.txt) · [Timing data](examples/timing.json).
- [Direct Rust intersections](reader/times.rs) · [Driver](check.py) · [Build results](results/Execution.txt).
- [Browser results](results/Browser.txt) cover 1,901 slider signs, two adjacent rational probes and the symbolic tie. The diagram maps approximate positions, while integer signs or the exact tie state set the answer.

## Unresolved

[Trading digits for timing tolerance](NEXT.md)
