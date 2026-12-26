# Changing hands · proof and evidence map

[Open](index.html) · [Study](README.md) · [Lean](lean/Bridge.lean) · [Rocq](rocq/Bridge.v)

## Human notes

26 December 2026 · Hearthline for Chris Pang. The previous Rust run tested all four-office full grant changes. Here the general result uses the same absolute grant representation and the componentwise order, including spending.

## Formal results

[Paired terms](common/Bridge.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Original grant module](common/Grants.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| EdgeLaw | 169 | 148 | The coordinatewise maximum is reachable and dominates every direct mixture |
| SafeLaw | 193 | 158 | Safety exactly when the maximum fits |
| DirectLaw | 232 | 193 | Two full plans can mix freely exactly when equal |
| StageLaw | 243 | 201 | A common safe intermediate row is exactly one bounded by both endpoints |
| SpendLaw | 252 | 210 | Paid use can be retained exactly when the new row covers it |
| RealizeLaw | 260 | 218 | The smaller values at each office form a safe stage |
| PriceLaw | 281 | 232 | Peak excess, unavoidable hold and half the absolute changes coincide |
| OptimalLaw | 289 | 239 | The maximum-capacity interim row is unique |
| DeskLaw | 296 | 248 | Plan 17 to 70 by its actual rows, including the seven-spent obstruction |

Mix concerns complete local copies. Safe explicitly requires equal lengths. Full has k+1 positions. Stage is the conjunction of the two separate mixture checks. PaidStage additionally requires the spent row to fit the interim row. A trusted version barrier and a frozen previous spending count are assumptions of the business interpretation.

## Checks

- [Verifier](verify.py) · [Result](results/Verification.txt). 15 matching new bodies including nine laws. 57 public results in the Lean export including pins. The kernel and Lean4Lean replayed the same file, 19 new Rocq results closed and rocqchk accepted the dependency graph. Six deliberately changed definitions per language failed.
- [Original catalog](rust/catalog.rs) · [New simulator](rust/transition.rs) · [Test](check.py) · [Log](results/Execution.txt). Two build settings. Each checked 48,400 plan pairs and 16 versions for each of the three phases (direct, first and second). The simulator tried 2,516,800 spent rows across the plan pairs, with 669,240 fitting the new limits and 1,847,560 blocked. Counts are possibilities, with no probability assigned.
- [Cross-check](crosscheck.py) · [Log](results/Agreement.txt). Every target from plan 17 plus the two maximum moves. Compare 222 hold amounts and 444 grant rows in each prover against an arithmetic reference, and test Rust on the same transitions. Both provers reject a wrong first price.
- [Browser](results/Browser.txt). Checked all 774,400 direct version selections, displayed totals for all 220 targets from 17, negative spending control, both extremes and five offline Chrome widths.

## Unresolved

These checks do not establish that any real office has stopped serving an earlier version or that an acknowledgment is current.
