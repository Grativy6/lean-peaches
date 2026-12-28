# The callback · proof and replay map

[Start](README.md) · [Inspector](index.html) · [Argument](ARGUMENT.md) · [Next question](NEXT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. This local exercise follows the transmission check in Before the trip. It uses the same price and error model. The new assumption is an accurate response from the original source.

## Formal scope

[Lean](lean/TheCallback.lean) · [Rocq](rocq/TheCallback.v) · [Common bodies](common/TheCallback.terms) · [Vocabulary](common/Vocabulary.txt) · [Replay record](results/Verification.txt)

The 24 main claims share 62 expression bodies including their statements. The expressions use separately implemented vocabulary, provided for human review. Earlier modules are pinned. Two Lean readers checked the same export. The Rocq results closed under the global context and passed rocqchk. Nine deliberate changes were rejected in each language. The paired specification supports comparison. It is not a formal translation between the two logics.

| Entry points | What to inspect |
| --- | --- |
| WordsLaw, DistinctLaw, MeaningLaw | Every word of the declared width occurs once. A compatible held origin means distance two on this sheet. |
| CensusLaw, IncidenceLaw, MultiplicityLaw, DeliveryLaw | Counts for all 256 membership masks. Distinct held arrivals and source events count different objects. |
| EdgesLaw, EncounterLaw, ColorsLaw | Which rows can share a hold and exactly when a fixed label separates them. |
| FourNamesLaw, SaturatedLaw, FourLabelsLaw, KeyReplyLaw, CapacityLaw | Four values are necessary and sufficient. At four, only the opposite pairs can share labels, and must do so. Two comparisons suffice. |
| ChallengeLaw, DecisionLaw, AfterLaw, LateChoiceLaw, NewOrderLaw | The three-sender witness and the separating line choices on every arrival. |
| TestLinesLaw, FixedLaw, ThreeNeededLaw, BestLaw | Every working fixed list of original line numbers distinguishes the whole catalogue. All five shortest increasing triples. |

Lean checks a concrete table of 256 candidate lists against the defining calculation before using it. Both the incidence and the per-list query test are composed from smaller checked equalities to stay within replay limits. Rocq computes those statements directly. The geometric proof in the [argument](ARGUMENT.md) explains the incidence pattern by hand. The formal laws establish it for the invoice using finite enumeration. The multiplicity for the empty mask counts all words without a distance-two origin. The general commercial claim still depends on the integrity of the declared observations.

## Execution and binding

- [Rust reader](call.rs) · [Direct counting](check.py) · [Test log](results/Execution.txt). Two optimization levels, 126,418 valid requests. All 256 messages, 128 fixed panels and 65,536 four-valued codes were compared. Every response pattern was tested on ordered lists of up to two questions. One case per longer ordered panel and 22 malformed requests were also tested.
- [Joint runner](crosscheck.py) · [Lean cases](examples/Tables.lean) · [Rocq cases](examples/Tables.v) · [Log](results/Agreement.txt). The 256 read results each carry their exact candidate list, decision, legal line questions, corresponding answers and fixed labels into both languages. The chosen panel separates the listed candidates and has one fewer question than the candidate count, truncated at zero. Ten alterations were rejected per language. The first-in-order tie breaker is checked by direct counting. The whole compiler and operating system are outside this claim.
- [File tool](certify.py) · [Reassignment controls](check_receipt.py) · [File results](results/Bound.txt). Reports include the input hash, source kit digests and both proof digests. Comparisons regenerate and recompile from separate inputs. The three expected output files are compared. Retain the input independently.
- [Offline JavaScript](index.html) · [Browser results](results/Browser.txt). A separate implementation tested at five widths on every arrival, every fixed panel and the matching one- and two-question replies. Exported files can be checked separately.

| Input | Review | Proofs |
| --- | --- | --- |
| [three](three.csv) | [JSON](examples/three/review.json) | [Lean](examples/three/Tables.lean) · [Rocq](examples/three/Tables.v) |
| [double](double.csv) | [JSON](examples/double/review.json) | [Lean](examples/double/Tables.lean) · [Rocq](examples/double/Tables.v) |
| [one](one.csv) | [JSON](examples/one/review.json) | [Lean](examples/one/Tables.lean) · [Rocq](examples/one/Tables.v) |
| [clean](clean.csv) | [JSON](examples/clean/review.json) | [Lean](examples/clean/Tables.lean) · [Rocq](examples/clean/Tables.v) |
| [repaired](repaired.csv) | [JSON](examples/repaired/review.json) | [Lean](examples/repaired/Tables.lean) · [Rocq](examples/repaired/Tables.v) |
| [outside](outside.csv) | [JSON](examples/outside/review.json) | [Lean](examples/outside/Tables.lean) · [Rocq](examples/outside/Tables.v) |

## Replay

Tested on Linux with Python 3.12.3, Lean 4.37.0-rc1 and leanexport, leanchecker and lean4lean, Rocq 9.3.1 including its standard library and rocqchk, and Rust 1.99.1. With these commands available, run from the extracted kit

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py three.csv --compare examples/three
python3 -B certify.py outside.csv --compare examples/outside
~~~

CSV input has a header `wire` followed by the eight binary digits in order 7 through 1 then K. Use plain ASCII with LF or CRLF and an optional final line ending. Leading zeros matter. The proofs rotate K to the front before comparing to the earlier order model. The origins are numbered 0 through 7 for A through H. Status identifiers 0 through 4 mean outside, clean, repair, single and ask. A single is the unique two-change source. Each line number is read in the order printed. In the formal numeric test the first answer is the least significant bit. The review and UI show answer lists in question order.

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O call.rs
./call <<'END'
read 01101100
lookup 01101100 63 11
score 12
score 124
code 23100132
END
~~~

Read prints the status, compatible letters, shortest panel, corresponding answer strings and decimal summary digits. A dash indicates an empty field. Lookup takes a wire, a list of distinct line numbers and a binary reply in that order. A dash stands for no question or answer. It returns every remaining order or a dash for no match. Score counts distinct held arrivals resolved by a fixed line list. Code performs the same calculation for a proposed assignment of eight base-four digits, in order A to H.

## Unresolved

[The visible question](NEXT.md). These checks cannot establish that the provider heard, understood or answered the question correctly.
