# One more copy · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Printed example](example.pdf) · [Shared statements](common/Rarest.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline on Dust under Christopher D. Pang’s forward workshop goal. All labels, budgets and locks are synthetic. The primary question is whether a fixed input can trigger a particular diagnostic under the usable convention. The range refers to the ability to design a test. It does not certify the reader under test, infer the truth of any record or issue a grant.

## Main results

[Lean](lean/Rarest.lean) · [Rocq](rocq/Rarest.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| CountLaw | 279 | 245 | A present kind has a positive multiplicity exactly when a position supplies it. |
| ExposeLaw | 289 | 254 | More gaps than missing kinds exactly when some present kind has no protected copy. |
| SecureLaw | 360 | 313 | Protecting such a kind consumes every copy but fills just one gap. The conflict veto is unchanged. |
| SpaceLaw | 391 | 338 | The slot loss bounds the charge of every exposed kind. |
| SourceLaw | 417 | 363 | Each 2 or 7 run exposes a present kind, covers the total and respects the recheck bound. |
| ChargeLaw | 424 | 371 | Every successful run yields an affordable cheapest split for every kind it exposes. |
| OpenLaw | 443 | 386 | The proposed starting mask has exactly the required number of open slots. |
| BuildLaw | 519 | 430 | Construct a mask and an exact-total setting for a chosen kind and recheck count. |
| BandLaw | 544 | 450 | On the minimum-total line, the route test is equivalent to reachability of a given split. |
| WithinLaw | 558 | 464 | Two upper limits suffice iff they include a point on the minimum-total line. |
| ReachLaw | 581 | 491 | A target is attainable iff one supplied kind works at its own price. |
| SevenLaw | 599 | 511 | Exact test for 7, including files with few missing kinds. |
| TwoLaw | 615 | 530 | Exact test for 2, including files with no conflicts. |
| NineLaw | 630 | 539 | Exact criterion for the third probe, 9. |
| FullLaw | 654 | 561 | Full usable coverage iff ordinary coverage and one present kind satisfying both cutoffs. |
| RareLaw | 675 | 581 | One lightest kind suffices for every affordable split. |
| FloorLaw | 679 | 588 | The charge of a lightest kind is attainable and optimal when the target is possible. |
| RarestLaw | 691 | 600 | Every lightest kind gives the same answer to full coverage. |
| ExistLaw | 722 | 624 | A lightest kind exists exactly when some required kind is present. |
| IntervalLaw | 750 | 651 | The full set of cheapest recheck counts is an integer interval. |
| BudgetLaw | 760 | 660 | A closed inequality resolves any pair of external caps. |
| EmptyLaw | 772 | 671 | Files with no present kind can never exercise either target. |
| ExampleLaw | 789 | 687 | One extra copy can preserve ordinary coverage and eliminate both 2 and 7. |

The selector h is false for code 2 and true for code 7. In the formal statements x starts at zero, so a position carries x+1 to represent kind x. The user sees the positive type number directly. B is the number of conflicting positions. M is the number of absent required kinds. F counts open slots, and U counts required kinds with no protected copy. A recheck allowance i must be at most F. The addition allowance j is at most the number of required kinds.

If U > F + j and i + j ≥ M, at least one present kind has no locked copy. Let it have c copies. Lock all of them in the comparison. The unrestricted gap bound on the modified mask gives U − 1 ≤ F − c + M. If all locks are safe, the stronger bound is U − 1 + B ≤ F − c + M. Together with i ≤ F these imply the lower bounds in the [walkthrough](README.md). The upper direction constructs masks with F = i.

For a rarest positive multiplicity the cheapest recheck interval is [L,H]. The second endpoint is min(M,n) for 2 and min(M,B−1) for 7, with subtraction truncated at zero. Empty intervals rule out the target entirely. With upper limits P and A, compute

**first = max(L, M − A)** and **last = min(P,H)**.

The setting is affordable exactly when first ≤ last. Every integer between them can serve as the recheck allowance with the balance in additions. The selected witness uses first. It also minimizes rechecks among more expensive settings that fit the caps. When no required kind is present, a separate impossibility proof applies.

## Compiled readers

[Rust](rust/rare.rs) · [Earlier alert table](rust/cover.rs) · [Slot reader](rust/slots.rs) · [Literal test](check.py) · [Compiled results](results/Execution.txt) · [Browser](results/Browser.txt)

~~~sh
rustc --edition=2021 -O -Dwarnings -C overflow-checks=yes rust/rare.rs -o rare
rustc --edition=2021 -O -Dwarnings -C overflow-checks=yes rust/slots.rs -o slots
printf '%s\n' 'profile 4 0,0,1,5,5' 'test 4 7 1 2 0,0,1,5,5' | ./rare
printf '%s\n' 'audit 4 1 2 0,0,1,5,5 11011' | ./slots
~~~

- **profile k labels** takes a comma-separated list of labels, or a dash for an empty file. It returns counts, one rarest label, the two cheapest intervals, the reachability of 9 and the resulting coverage bit.
- **test k target P A labels** uses target 2 or 7. It distinguishes absent, over budget and fits. A successful result includes the interval, both allowances and a lock string in file order. Ties in the least positive frequency use the lowest type label. Each 1 protects a position in this test.
- The native protocol supports up to 4,096 records, kinds and units per allowance and 65,536 ASCII bytes per request. Rust counts the labels and constructs the setting in linear time in the file length plus type count.

Two builds were checked against an exhaustive sweep of 2,829 small ordered lists and 126 larger cases, with 126,926 pairs of outer caps across targets. The reference enumerated all usable masks and allowances on these inputs. Each constructed witness went back through the original slot reader. Structured checks at the native bounds and malformed inputs are separate. The browser repeated the small exercise, including both interval endpoints. These finite runs test the implementations.

## Concrete evidence

[Generator](certify.py) · [Driver](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Examples](results/Agreement.txt) · [File checks](results/Receipt.txt) · [Direct requests](results/CLI.txt)

The readers check every declared type count, one least positive count when present, the three coverage probes and both entire interval statements. For the requested target they check all cheapest splits within the stated caps, existence or absence of a feasible test, and any submitted minimum-recheck witness. Fifteen cases give 105 audited declarations. Each language rejected twelve changes, including a nonminimal choice of type and the wrong protected slot. The driver checks conversion from the supplied file, the source digest, tie-breaking and presentation. The mathematical claims begin at the numerical inputs.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` and `python3 -B check_cli.py` for the binding tests, then try the [two saved inputs](README.md#replay).

## Unresolved

When a warning is reachable, can we tell how many lock settings and budgets trigger it? When does code 7 have exactly one setting?
