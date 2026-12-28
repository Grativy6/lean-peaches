# Two envelopes. No names. · basket 57

[Play](index.html) · [Read](README.md) · [Print](example.pdf) · [Reasoning](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. This local study follows basket 56 and the Chain Theorem by Chris and Chat Hearthline. It answers the two-table question for the appearance equations.

## The paired proof

[Common statements](common/BlindTables.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BlindTables.lean) · [Rocq](rocq/BlindTables.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

| Law names, omitting Law | Scope |
| --- | --- |
| Remove, Equality | Subtract one copy at a time and test exact equality of bags. |
| Length, Foot, Least, Pair, Ratio | Block sizes, extrema, complementary entries and factor recovery. |
| Width, Scale, Head, Peel, Recover | Recover M and peel arbitrary permutations with bounded recursion. |
| Both, Only, Transport | Recover both lists, prove uniqueness and preserve the answer under reordering the chains. |
| Test, Exact, Refuse, Shuffle | Characterize acceptance and refusal, including reordered input. |
| Quota, Double, Empty | Infer the scale, reject every repeated pair x,x for x>1 in A and characterize an empty A. |
| Side, West, North | Equal selected information can conceal a different manual at 13 and 25 drawers. |

The two languages share 49 written bodies, including 25 statements. Inspect the primitive definitions and their types in both languages. The verifier compares them to the review file. It does not prove equivalence of two logics. Lean checked 25 public results, with 22 private helpers and 52 pinned public results. Its two readers used one export. All 48 new Rocq declarations passed the assumption audit. Dependency checking ran with rocqchk. Twelve mutations failed inside proofs per language.

## Readers

- [Rust](clerk.rs) · [Card recurrence](check.py) · [Direct cards](recover.py) · [Results](results/Execution.txt). Two builds at optimization levels 0 and 3 with overflow checks. For each prefix the recurrence tracks the last mark, cost, number of paths and per-drawer appearances. The two cheapest layers combine over chains. The comparison covers all 23,274 eligible length multisets through 43 drawers and 75,199 explicit cards from 260 families through 23 drawers. Each build caught 21,310 sampled one-slip changes and 65 scaled counterfeits. Five larger cases include a 195-drawer manual with 2^92 smallest cards.
- [Bridge generator](crosscheck.py) · [Lean helper](proof/Reader.lean) · [Rocq helper](proof/Reader.v) · [All Lean cases](examples/Tables.lean) · [All Rocq cases](examples/Tables.v) · [Results](results/Agreement.txt). Nine positive and eight negative claims. Both languages rejected nine altered claims each. The formal negative is impossibility under the equations. The name of the first diagnostic is a program observation.
- [CSV reader](certify.py) · [Tests](check_receipt.py) · [Log](results/Bound.txt). Seven byte-specific receipts and 89 negative cases. An input digest lets a reviewer compare the files, without authenticating the sender.
- [Browser checks](results/Browser.txt). Five widths, 17 cases, seven matching example downloads, 251 size-limited profiles through 23 drawers, 1,264 group selections and 908 exchanges. The highlights assign one copy to one group at a time. Changing assignments does not establish provenance.

## Files for the two-row reader

| Submitted slips | Reconstructed proof receipt |
| --- | --- |
| [first](./first.csv) | [Lean](examples/first/Tables.lean) · [Rocq](examples/first/Tables.v) · [Report](examples/first/review.json) |
| [scaled](./scaled.csv) | [Lean](examples/scaled/Tables.lean) · [Rocq](examples/scaled/Tables.v) · [Report](examples/scaled/review.json) |
| [mixed](./mixed.csv) | [Lean](examples/mixed/Tables.lean) · [Rocq](examples/mixed/Tables.v) · [Report](examples/mixed/review.json) |
| [north](./north.csv) | [Lean](examples/north/Tables.lean) · [Rocq](examples/north/Tables.v) · [Report](examples/north/review.json) |
| [two-extra](./two-extra.csv) | [Lean](examples/two-extra/Tables.lean) · [Rocq](examples/two-extra/Tables.v) · [Report](examples/two-extra/review.json) |
| [tie-a](./tie-a.csv) | [Lean](examples/tie-a/Tables.lean) · [Rocq](examples/tie-a/Tables.v) · [Report](examples/tie-a/review.json) |
| [seventeen](./seventeen.csv) | [Lean](examples/seventeen/Tables.lean) · [Rocq](examples/seventeen/Tables.v) · [Report](examples/seventeen/review.json) |

## Replay

The page runs offline. The proof suite uses Python 3.12.3 without additional packages, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 including the standard library and rocqchk, and rustc 1.99.1. Run the scripts from the extracted directory. Keep the files under lean, rocq, proof and common in place.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py scaled.csv --compare examples/scaled
python3 -B distance.py
python3 -B recover_scale.py
~~~

For the standalone reader, build with `rustc --edition=2021 -C overflow-checks=true -O clerk.rs`. Write one request per line on standard input with one space between fields. The first example generates the second. The third is a scaled counterfeit.

~~~text
make 2,3,3,3,6
read 2,2,4,4,4,4,6,6 16,16,16,16,16,16
read 2,2 8,8,8,8,8,8
read - 2,2,2,2,2,2
~~~

A successful reply begins with manual followed by M, drawer count, blank allowance and sorted lengths. Each envelope is a comma-separated list of positive, unpadded decimal counts, or a dash. The Rust reader accepts up to 191 total entries and counts up to 2^108. The scale it infers is at most 2^109. Each tested factor is at most 191 before a block is allocated, so the largest intermediate in an odd block stays below 2^125. When rebuilding, the product of even factors is at most 2^95 since a ≤ 2^(a−1) and each such factor spends 2(a−1) slips. The bound applies to valid packets and to candidates after all strips fit. Syntax and size diagnostics carry no mathematical verdict.

The page and individual CSV replay use a smaller format of up to 22 total entries with counts through 128. Proof generation also declines if the apparent even product during the formal trial would exceed 256. This resource limit can apply to bad inputs whose trial guesses cannot consume a slip. Declining a large job differs from proving a rejection. Successful replay is about the two input bags under the equations. No theorem identifies the actual branch or establishes the truth of a sender’s report.

## Unresolved

[How far apart are valid packets?](ONE-SLIP.md) · [Distance pilot](distance.py) · [Output](results/Distance.txt) · [Second envelope alone](recover_scale.py) · [Output](results/Peak.txt). These computations and hand arguments are separate from the paired results above. The unrestricted reduction from lamps to profile equations also awaits a paired proof.
