# Every quote is essential · proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Statement bodies](common/EveryQuote.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. Cap and item choices are inputs. The original alignment, exact prices, source authority, operational schedule and permission to change records require separate evidence.

## General argument

[Lean](lean/EveryQuote.lean) · [Rocq](rocq/EveryQuote.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| EdgeLaw | 191 | 215 | One full test when the cap is zero or covers everything. |
| PascalLaw | 204 | 223 | Split full tests by inclusion of the last item. |
| SizeLaw | 222 | 241 | Every card selects exactly min(t, k) items. |
| SpreadLaw | 245 | 262 | Every allowed review extends to at least one card. |
| DistinctLaw | 316 | 315 | One card contained in another has the same index. |
| AssignLaw | 332 | 329 | Each indispensable quote gets a competing row and card within the stated budget. |
| UniqueLaw | 355 | 352 | Two distinct essential rows cannot share that pair. |
| BoundLaw | 371 | 374 | The ratio is at most the number of cards, even for two arbitrary equivalent lists. |
| SharpLaw | 394 | 392 | One specialist per card and one broad quote reach the bound. |
| ExactLaw | 413 | 406 | A proposed factor works exactly when it is at least this large. |
| FullLaw | 423 | 415 | In both boundary regimes the factor is one. |
| PairsLaw | 439 | 432 | Twice the number of pairs of items is t times (t − 1), for t at least two. |
| NextLaw | 452 | 440 | With k less than t, one extra item distinguishes the sharp example. |
| DeleteLaw | 463 | 452 | Sole-match tests exist exactly when every single omission loses a match. |
| WhenLaw | 482 | 467 | Only boundary caps give a universal factor of one. |
| ExampleLaw | 502 | 478 | For seventeen items and a pair cap the specialist list has 17 × 8 members. |

A quote word uses 1 for disagreement. A test uses 1 for an inspected item. In each proof, size counts true entries below t. Ways and card produce the Pascal count and indexed family. Their recursive definitions are in the two vocabulary headers. Review those before the 28 matching statement and definition bodies. The recurrence and the boundary cases identify Ways with choose(t, min(t,k)). There is no dependency on a named binomial theorem.

The formal comparison concerns two lists answering every permitted subset the same way. It includes two working copies of the same original by transitivity. It does not require an optimal competitor or one broad quote. Lean uses choice to pick a label per essential quote. Rocq builds the selection by finite induction. Both apply the earlier label-capacity theorem. The Lean audit covers 16 new theorems and 52 pinned results. Rocq separately reports 31 new proofs including helper lemmas. Five alterations failed per prover.

## A particular handoff

- [Input](visible.tsv) · [JSON receipt](examples/demo/review.json) · [Lean report](examples/demo/Invoice.lean) · [Rocq report](examples/demo/Invoice.v) · [Replay](results/Save.txt).
- [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v). Each proves that if retained and complete reduce to true then the selected indices are in range, all allowed answers survive, the list is irreducible and each supplied witness works. Completeness challenges every original with every full review restricted to items it actually matches.
- [Case compiler](crosscheck.py) · [Eleven Lean cases](examples/Invoice.lean) · [Eleven Rocq cases](examples/Invoice.v) · [Audit log](results/Agreement.txt). In each language the reader and all 11 outcomes passed. Six changes failed including a larger cap, lost quote, nonunique or oversized witness, unknown slot and duplicate.
- [Receipt utility](certify.py) · [Tests](check_receipt.py) · [Results](results/Receipt.txt). Two caps, two proof-backed lists each and 21 refusals. The comparison reads the intended request separately and compiles only locally rebuilt sources. Identical final lists can share proof files despite a changed schedule.

Receipt inputs allow 0–5 visible lines, up to 10 quotes and caps 0–17. The TSV requires at least one named quote, UTF-8, tabs, up to 256 KiB, distinct nonempty labels, and nonnegative amounts with up to nine whole digits and two decimal places. Use the exact same bytes for a saved TSV receipt. A flag-only receipt omits the sheet digest. Review lists and comparison patterns can themselves be sensitive. Order indices and output quote IDs start at 1. Formal rows and items start at 0.

## Executable scope

[Rust](rust/orders.rs) · [Python comparison](check.py) · [Results](results/Execution.txt) · [Offline browser tests](results/Browser.txt)

The run command reads a full attempted order, tries every removal once and returns the final rows with a smallest sole-match mask each. Each earlier reason to keep a quote remains valid after later removals. The all command instead counts every permutation by recording the pending and already removed sets. Each possible next choice contributes the current count. A 1 in an output subset selects that quote, low bit first. The direct Rust limits are 17 items and cap, 160 quotes for one order and 10 for all orders. An empty word on a zero-item sheet is a dash. With no quotes an explicit order is also a dash.

~~~sh
bin="$(mktemp -d)/quote-orders"
rustc -Dwarnings --edition=2021 -O rust/orders.rs -o "$bin"
printf '%s\n' 'run 4 1 4,1,2,3 0011 0101 0110 1001' 'all 4 1 0011 0101 0110 1001' | "$bin"
~~~

The example returns A, B and C with witnesses 2, 4 and 8. Distribution entries 7:8 and 12:16 mean eight orders for A+B+C, sixteen for C+D. Both Rust profiles were compared to 55,462 explicit permutations on 4,490 indexed tables with caps, plus the two featured exercises. The smaller grid uses t = 0, 1, 2, 3 with at most 5, 5, 4, 3 quotes respectively and caps zero through t+1. In 120 cases several terminal sizes occur. The stress set covers 105 fitting Pascal families and 16 format errors per build. The browser uses a separate implementation. Its checks covered 1,152 explicit orders, 324 factor settings and five widths.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` as the handoff test. A replay may be expensive on dense cases. An incomplete replay proves nothing about the proposal.

## Unresolved

Can we certify the actual order as well as the final subset?
