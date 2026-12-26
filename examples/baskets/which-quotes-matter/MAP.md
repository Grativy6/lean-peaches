# Which quotes matter? · proof and replay map

[Argument](README.md) · [Viewer](index.html) · [Common statements](common/KeepQuotes.terms) · [Primitive meanings](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. A retained working copy must preserve existence on every possible selection of items for every allowed hidden completion. The user supplies the grouping. The choice of first representative among tied patterns is a reader convention.

## General proof

[Lean](lean/KeepQuotes.lean) · [Rocq](rocq/KeepQuotes.v) · [Verifier](verify.py) · [Result](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ChainLaw | 127 | 146 | Replacement is transitive. |
| TransferLaw | 131 | 152 | Moving to a covering quote preserves the visible and hidden matches. |
| ScreenLaw | 146 | 168 | The distinguishing assignment respects the original visible values and groups. |
| ProbeLaw | 161 | 184 | Exactly the covering quotes pass the distinguishing view. |
| GapLaw | 189 | 205 | An uncovered original supplies a concrete yes-to-no error. |
| ExactLaw | 196 | 214 | Valid selection and full coverage are necessary and sufficient for every positive hidden count. |
| CostsLaw | 216 | 232 | Every sound copy preserves the minimum conflict size on each allowed completion. |
| ExchangeLaw | 232 | 248 | A tight cover has an equivalent representative in every other cover. |
| BudgetLaw | 253 | 257 | Distinct tight slots need distinct representatives in any competitor. |
| DiscardLaw | 272 | 265 | One retained replacement can take over a redundant slot’s assignments. |
| PriceLaw | 295 | 279 | Validity, coverage and absence of redundancy characterize every smallest copy. |
| StillLaw | 316 | 296 | Changing the positive count of hidden items cannot change which copies are smallest. |

Serves i j means **j can replace i**. A view can use repeats and blanks. Probe queries every visible item i matches and the first withheld position, using that position again to fill any spare slots. Screen makes just the original group agree there. Pull reads a list of original positions. Tight compares slots, so even a duplicate slot cannot help a minimum. CostsLaw uses the equivalence between a failed view and a conflict, then transfers the defining universal bound. The proof imports the existing price vocabulary without assuming any particular quote is authorized.

## Reader and fresh receipts

[Sample receipt](examples/demo/copy.json) · [Concrete Lean](examples/demo/Review.lean) · [Concrete Rocq](examples/demo/Review.v) · [Original output](results/Save.txt)

The main claim is **claim_0**. The proof checks the suggested optimum as well as the requested selection, for every positive hidden count. A failed proposal includes a concrete altered outcome. In a successful but oversized copy, the certificate gives soundness and demonstrates a smaller choice. The common formulas and Boolean checking helpers are visible in [Lean](proof/Certificate.lean) and [Rocq](proof/Certificate.v). Each helper is recompiled as part of a generated proof.

The [CLI](certify.py) accepts pre-redacted UTF-8 TSV files, up to 17 visible rows and 64 named quotes. Use complete nonnegative decimals in one unit, up to nine whole digits and two decimals. Index names in the commands start at 1. The proof files use 0-based indices. On real inputs, supply your intended group and column list from outside the receipt. The visible digest binds the supplied bytes. A grid-only request makes no assertion about original prices.

~~~sh
python3 -B certify.py --case "2 1,2 1:10 1:01 1:11 2:10"
rustc -Dwarnings --edition=2021 -O rust/keep.rs -o keep
printf '%s\n' '2 1,2 1:10 1:01 1:11 2:10' '2 best 1:10 1:01 1:11 1:10' | ./keep
~~~

The first field is visible line count. The second is **best**, a comma-separated subset of quote positions, or a dash for none. Each remaining field gives one group number from 1 to 64 and one mismatch word. The first character names the first line. One means disagreement. A dash stands for an empty word with no visible lines. Each reply lists a minimum set, one replacement per original, and a verdict. For **gap** it then gives an uncovered original, a visible-item bit mask with the lowest bit for the first line, and the group for the hypothetical extra match. The formal proof constructs its own probe from the original index and the supplied table.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Use `python3 -B survey.py` and `python3 -B check_receipt.py` for the first search and concrete source controls. The proof tool regenerates the sources before compiling, including during comparison. Its compiler and time limits can prevent issuance for large inputs.

## Evidence

- [Verification](results/Verification.txt). 23 shared definitions, 12 new paired laws. Both readers accepted the export of 12 new Lean names and 92 pinned results. The 17 new Rocq proofs closed and rocqchk passed. The audit originally flagged the predicate name Admit. We changed it to InScope on both sides and preserved the strict check. Five false variants failed per prover.
- [Direct survey](results/Survey.txt) · [Reader](rust/keep.rs) · [Execution](results/Execution.txt) · [Tests](check.py). Literal enumeration over 4,864 table, grouping and width combinations. Two Rust builds tested on 73,250 candidate copies. All 55,880 failed-copy probes replayed. Another 864 inputs tested sizes through 17 visible lines and 64 quotes.
- [Generated source](crosscheck.py) · [Results](results/Agreement.txt). Twelve selections, including empty, extra, failed and interchangeable examples. Both provers rejected wrong grouping, duplicated representative, reversed assignment and a fabricated gap. The first negative fixture stopped in Python. We isolated the false minimum while retaining a valid oversized proposal to send the wrong claim through both kernels.
- [Handoff test](check_receipt.py) · [Log](results/Receipt.txt). Different source, same disagreement pattern, altered scope, duplicate slots and modified proof bytes were rejected.
- [Viewer checks](results/Browser.txt). 2,560 direct comparisons and five widths, with shared and separate groups, local visible input and the 64-quote case. The preview is separate from the actual proof machinery.

## Unresolved

The comparisons may have other dependencies beyond the declared groups. The scope permits every independently chosen group flag and every choice of visible and hidden items. Restricting either can make the present test stronger than necessary.
