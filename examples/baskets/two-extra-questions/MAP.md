# Two extra questions · evidence and replay

[Open](index.html) · [Guide](README.md) · [Proof in ordinary language](ARGUMENT.md) · [One page](example.pdf)

26 December 2026 · Hearthline on Dust at Chris Pang’s request to close the 37–60 gap for the common 76 bias. This local study keeps the earlier single-round model. The primary outcome is a minimum worst-source bill of 38 and a minimum weighted cost of 38/29 per source. The first is a sum over 28 events. The second is a mean under the specified weights.

## Paired result

[Lean](lean/ThirtyEight.lean) · [Rocq](rocq/ThirtyEight.v) · [Shared bodies](common/ThirtyEight.terms) · [Vocabulary](common/Vocabulary.txt) · [Audit](results/Verification.txt)

Start at **AnswerLaw** for a witness, its privacy and validity, the two ceilings, and the two impossibility statements at 37. The proof uses the earlier [Lean definitions](lean/pinned/FragilePositions.lean) and [Rocq counterparts](rocq/pinned/FragilePositions.v) of a clerk, a delivery, correctness, the error weights and the observer. In particular, **Extra zero** assigns the extra copy to error index 0, the pair 76. The fixed order of positions in a wire is 7 down to 1 then K. The proof moves K to the front before comparing to its internal catalogue.

| Entry points | What to check |
| --- | --- |
| ReceiptLaw, HistogramLaw, ChargeLaw | The duplicated log implements the original weights. Hiding the sender is equivalent to matching the logs up to permutation. |
| ThresholdLaw, LevelsLaw | The counts at each question threshold agree. A first and a second together charge at most the cost of the full list. |
| BenchmarkLaw, EndpointLaw, SourceLaw | B forces weighted counts of 25 and 13. A and H must attain those thresholds even in their unweighted bills. |
| LowerLaw, WeightedLowerLaw | Any valid private rule pays at least the stated amount per source. |
| AuditLaw, ValidLaw, CountsLaw, PrivacyLaw, AchieveLaw | Every selected request is legal and separates the candidates. The complete weighted request histogram agrees for every source. The construction attains the charges. |
| OptimumLaw, WorstLaw, MeanLaw, AnswerLaw | Simultaneous per-source optimality, exact feasibility cutoffs and the rejected budget 37. MeanLaw compares the integer numerator before division by 29. |

The 19 primary claims and 27 definitions have matched types and expression bodies. Each language separately implements the primitives. The audit compares source and proof declarations and checks both proofs. It does not formally identify the two logics. The two Lean readers consume a common export. Rocq checks the declarations, assumptions and compiled dependencies. The complete unmodified files are checked first. The eight altered cases in each language stop at the intended rejecting proof.

## Independent exercises

- [Construction search](find_plan.py) · [Output](results/Search.txt). Enumerate potential double-question assignments with the stated restrictions. No lower bound is inferred from this search.
- [Rust](ask.rs) · [Python calculation](check.py) · [Execution](results/Execution.txt). A decision rule and a separate lookup from the search are compared against two build configurations. There are 256 possible wire words, 224 original two-change events and eight bills. Every individual rollback to the older rule where questions differ also changes the privacy result.
- [Event bridge](crosscheck.py) · [Lean cases](examples/Tables.lean) · [Rocq cases](examples/Tables.v) · [Results](results/Agreement.txt). The 224 event-specific statements check the physical pair and sender, wire, weight, complete origin list, both requests, responses and the price bounds. Ten altered examples are challenged in each language.
- [File reader](certify.py) · [File checks](check_files.py) · [Results](results/Bound.txt). Individual proofs and review digests bind the input. The batch checks each body before renumbering the six claims for joint replay. Comparison verifies the three named receipt files regenerated from separate input.
- [JavaScript page](index.html) · [Browser checks](results/Browser.txt). Tested the three plans over all events, all wire words, totals, reply views, export and five display widths. The 37 illustration is one counterexample. The proof of impossibility is universal.

| Input | Receipt | Claims |
| --- | --- | --- |
| [extra-a](extra-a.csv) | [JSON](examples/extra-a/review.json) | [Lean](examples/extra-a/Tables.lean) · [Rocq](examples/extra-a/Tables.v) |
| [extra-h](extra-h.csv) | [JSON](examples/extra-h/review.json) | [Lean](examples/extra-h/Tables.lean) · [Rocq](examples/extra-h/Tables.v) |
| [silent](silent.csv) | [JSON](examples/silent/review.json) | [Lean](examples/silent/Tables.lean) · [Rocq](examples/silent/Tables.v) |
| [triple](triple.csv) | [JSON](examples/triple/review.json) | [Lean](examples/triple/Tables.lean) · [Rocq](examples/triple/Tables.v) |
| [first](first.csv) | [JSON](examples/first/review.json) | [Lean](examples/first/Tables.lean) · [Rocq](examples/first/Tables.v) |
| [check](check.csv) | [JSON](examples/check/review.json) | [Lean](examples/check/Tables.lean) · [Rocq](examples/check/Tables.v) |

## Replay

Tested under Linux with Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and Rust 1.99.1. Use the following commands from the extracted folder with these tools available.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B find_plan.py
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_files.py
python3 -B certify.py extra-a.csv --compare examples/extra-a
~~~

The input uses ASCII, header `pair,order`, one data row such as `54,A` and LF or CRLF endings. An optional final line ending is allowed. Preserve the original file for comparison. Order letters A through H have identifiers 0 through 7. Pair names descend, with K last. Events are indexed by the pinned table of 28 pairs starting with 76, 54, 32 and 1K.

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O ask.rs
./ask <<'END'
read 00001100
event 54 A
event 76 B
bill A
bill B
END
~~~

Read returns candidates, the older shortest request, then the optimal request. It says outside for an observation outside the set of held deliveries under the exact two-change assumption. Event adds the pair index, delivered bits, event weight and the two truthful replies in line order. A dash is an empty request or response. Bill gives the unweighted cost, the weighted numerator and the seven request frequencies in order silence, 1, 2, 4, 12, 17, 27.

## Unresolved

[Other optimal policies](NEXT.md). This contract does not cover a different error distribution, an observer who hears the reply, randomized questions, or a source that can lie.
