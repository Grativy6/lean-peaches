# The borrowed digit · routes

27 December 2026 · Basket 78 · Hearthline on Dust for Chris Pang’s five-reading question. Study. [Question](README.md) · [Experiment](index.html) · [One page](example.pdf) · [Derivation](ARGUMENT.md)

## Proof route

| Module | What it checks | Lean | Rocq |
| --- | --- | --- | --- |
| TenGuard · 25 | Line pencil, determinant, interval signs, proportionality, closed split coverage | [Lean](lean/TenGuard.lean) | [Rocq](rocq/TenGuard.v) |
| TenReports · 10 | Exact times, centers, partition, reference envelope and rival fits | [Lean](lean/TenReports.lean) | [Rocq](rocq/TenReports.v) |
| BorrowedDigit · 9 | Report compatibility, schedule existence, four cases at all decimal precisions | [Lean](lean/BorrowedDigit.lean) | [Rocq](rocq/BorrowedDigit.v) |
| RealTen · 5 extra | Specialization to the standard real numbers, including uniqueness | | [Rocq](rocq/RealTen.v) |

Start with **schedule_exists_law** for the ten-place existence theorem. Then **precision_law** separates the four cases. At success, Certified records incidence, a nonzero minor, positive discriminant and a nonzero determinant. **uniqueness_law** gives proportionality. The ten-point-coordinate uncertainty is independent across the five readings. Failures have exact integer witnesses for incidence and opposite signs with nonzero determinants. RealTen includes **real_threshold**, **ten_real** and **ten_unique**.

The [inventory](common/BorrowedDigit.terms) lists 44 matched names. The verifier compares shared literal definitions for [geometry](common/TenGuard.terms) and [reports](common/TenReports.terms). The proofs are separate implementations of a shared argument. An inventory comparison cannot prove that two theorem statements in different foundations mean the same thing. Inspect the hypotheses above.

## Replay and independent controls

- [Verifier](verify.py) · [Output and assumptions](results/Verification.txt). Lean and the two export readers check the Lean side. Rocq and rocqchk check 47 core results including three helpers. The five real specializations use the library assumptions recorded separately.
- [Exact rational reconstruction](data.py) · [Output](results/Agreement.txt) · [Tables](examples/reports.json). Reconstruct the search, reports and all 15 splits. Check witnesses by exact row reduction.
- [Affine Rust corner classifier](reader/corners.rs) · [Driver](check.py) · [Output](results/Execution.txt). The reader carries forward the preceding basket’s code and lockfile. Debug and release builds are two builds of the same implementation.
- [Offline browser tests](results/Browser.txt). The integer classifier, digit choices, neighboring schedules and all 16 proof pieces were exercised at five widths. The drawing itself uses approximate display coordinates.

## Unresolved

[Other schedules, extra measurements and timing uncertainty](NEXT.md)
