# One row away · proof and replay map

[Question](README.md) · [Local demo](index.html) · [Shared terms](common/Fingerprint.terms) · [Primitive dictionaries](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. The paired proofs classify complete valid policies at the second-highest minimum. A real packet does not prove that its sender followed the selector. All data here are fictional.

## Trace a claim

[Lean](lean/Fingerprint.lean) · [Rocq](rocq/Fingerprint.v) · [Verifier](verify.py)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| FanLaw | 258 | 173 | Opposite slopes yield n distinct bends. |
| RootLaw | 342 | 237 | The empty view is a bend at the second maximum. |
| SlopeLaw | 396 | 284 | One singleton has the exceptional sign. |
| FormLaw | 669 | 500 | The slopes force the entire formula. |
| BuildLaw | 864 | 646 | Every signed singleton edit achieves the bound. |
| TemplateLaw | 699 | 533 | The underlying balanced splits need every nonempty row. |
| StarLaw | 906 | 680 | Omitted views lie exactly one edge from the exceptional singleton. |
| IndexLaw | 927 | 695 | At n ≥ 3 equal omission sets are equivalent to the same exceptional index. |
| ReadLaw | 957 | 717 | Any singleton tests equality of the two office choices. |
| TwoLaw | 963 | 724 | The two descriptions per table at n = 2 agree. |
| ExactLaw | 970 | 744 | The classification holds in both directions. |
| RevealLaw | 981 | 760 | The omitted labels and one singleton value force equality for n ≥ 3. |

The reference rule is A’s full table. In [Keep](lean/pinned/Keep.lean), Allowed quantifies over B and ExactLaw connects adequate observations with all individually editable rows. [Roof](lean/pinned/Roof.lean) calls a noneditable row Spare. Runner requires exactly n spare views, counting the empty view once. Views are equal on the first n coordinates. Matches is pointwise equality on all inputs. All modules needed to replay both proofs are included under lean and rocq. The table counts in the article combine these laws with ordinary finite counting.

## Try the reader

~~~sh
rustc --edition=2021 -Dwarnings -O rust/fingerprint.rs -o fingerprint
printf '%s\n' 'shortest 5 3,5,9,17' 'shortest 5 3,5,9,17 0 1' 'shortest 4 3,5,6' | ./fingerprint
~~~

The command names the promise, n from 2 to 9, distinct omitted nonempty masks in any order and an optional zero-based singleton index and its grant to A. In the browser receipt 1 is bit 0. Each output word lists all of A’s grants in increasing subset-mask order starting with the empty view. The first line returns two words, the second one. The triangle on the last line lacks a common receipt, so it returns invalid. This rejection concerns the proposed shortest list only.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

For the earlier discovery scan, run `python3 -B census.py` as well.

## Evidence

- [Verification](results/Verification.txt). The 20 shared bodies include 12 law statements. Lean checked 12 new public results and 69 dependencies in the public list. Both proof readers accepted the same Lean export. Rocq reported 50 closed proofs including helpers and rocqchk passed. Each system rejected five false alterations in the proofs.
- [Reader](rust/fingerprint.rs) · [Tests](check.py) · [Measurements](results/Execution.txt). Debug and optimized builds answered 3,892 messages each. This includes all sets of n−1 distinct pair labels through n = 6 and canonical tables through n = 9. [Selector](rust/select.rs) and [square witness](rust/roof.rs) check the reconstructed policies by other routes. [Census](census.py) generates all valid rules by proper three-colorings through five. The test also checks the local criterion at every omitted pair and includes a valid counterexample to assuming minimality.
- [Reductions](crosscheck.py) · [Agreement](results/Agreement.txt). The Rust builds supplied grants for 28 descriptions over 512 views, including duplicate descriptions at two. Lean and Rocq each checked 1,536 equalities on grants, baseline and distance. Both rejected a wrong first grant. The reader is tested on this scope. Its source has no universal refinement proof.
- [Browser](results/Browser.txt). The page uses recorded finite counts and the explicit formula. Offline Chrome checked all three promises and display levels, every listed receipt and both values, at five widths. It runs locally without uploading anything.

## Unresolved

The selection procedure is side information. Inferring how the sender selected a list from its shape alone would exceed this result.
