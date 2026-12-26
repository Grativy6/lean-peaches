# The last spent part

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Open the experiment](index.html) · [Proof map](MAP.md) · [Common contract](common/LastSpent.terms) · [Rust witness](rust/witness.rs)

## Human notes

The previous compact desk passed every whole-mark interruption test. Allowing the wires of the new mark to arrive separately changed the result. Which visits are still protected? Can a reviewer show the clerk an actual wrong ledger for the others?

**A first visit is protected exactly when there is no spent part to its right in packing order. Every second visit is vulnerable.** “Protected” means no combination of old and new bits represents a third valid state. Both complete endpoints remain admissible. “Vulnerable” means at least one such mixture exists, without predicting whether it will occur.

## Try the smallest order effect

Two parts have counts 0 and 2. Service the unused one first. The shorter payload can be read in the longer layout as the counts 2 and 0. It transfers which part appears spent. Reverse the order of the two entries and repeat the very same job. The rightmost zero now disappears harmlessly. The app offers five parts so you can try the effect with other entries in between.

## What the counter stores

Read a ledger of n counts, each in {0,1,2}. A legacy bit marks each 1. Pack the remaining positions into a binary number in order, low bit first. A 0 contributes zero and a 2 contributes one. Unused high positions in this n-bit payload are zero. The final high bit of the side mark records whether the number of legacy flags is odd.

Each visit changes just one legacy flag. One endpoint has 1 there, the other has 0 or 2. Call these picks the short and long layouts, according to how many positions are in the payload. Interruption can source every bit separately from either endpoint.

## The test and its witness

**Equal payloads suffice.** Every mixture still has that payload. The legacy flags have only two possible patterns, and each one determines how to unpack it. The bank must match the flags. The only possible completed images are the endpoints.

**Different payloads expose a third state.** Use the legacy flags and bank from the long layout and the low payload from the short one. The short value fits in the longer field. It differs from the long value, so the new ledger differs from that endpoint. Its flags disagree with the other endpoint. All fields are legal. This argument provides a concrete example for every vulnerable edit.

The digits to the left of the edited part are shared, so cancel them. Write v for the payload to the right. A first visit compares 2v with v, equal exactly at zero. A second compares v with 2v+1, never equal. The quantity v vanishes precisely when the suffix contains no 2.

## Count without simulating failures

Make a paper copy of a protected first visit and place a 2 at the edited position. That 2 is the last one. Conversely take any ledger containing a 2, find the last one and turn it back into a 0. A first visit there is protected. The correspondence is one-to-one. The paper copy is used to count, never saved to the desk.

There are **3^n − 2^n** protected edits. There are 3^n ledgers and 2^n lack a 2. For n ≥ 1, there are 2n·3^(n−1) legal edits in total, by choosing a position, first or second visit and the remaining counts. The empty desk has no edits.

| Parts | Legal edits | Protected | Can yield a third ledger |
| ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 1 |
| 2 | 12 | 5 | 7 |
| 7 | 10,206 | 2,059 | 8,147 |
| 17 | 1,463,588,514 | 129,009,091 | 1,334,579,423 |

These are counts of distinct opportunities. Actual visit frequencies, write ordering and failure modes require measurements. Reordering the register redistributes the protected cases. It cannot change the total.

## Ask for an example

Build both programs with rustc. Give witness a row followed by the zero-based index to visit. A vulnerable answer is an input line for the previous desk reader. For the two-key example, entering “02 0” produces “C 2 0 1”, which the unchanged reader decodes as “20”. The intended update was “12”. Enter “20 1” for the reversed arrangement. The shell example builds into a new scratch directory.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/witness.rs -o "$scratch/witness"
rustc --edition=2021 rust/desk.rs -o "$scratch/desk"
printf '02 0\n' | "$scratch/witness" | "$scratch/desk"
printf '20 1\n' | "$scratch/witness"
~~~

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

Can a buyer reorder the parts to protect the visits they see most often? A change to a live layout would itself need a migration protocol. The reader here is only a model.
