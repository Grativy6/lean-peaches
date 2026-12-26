# The third explanation

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Step through the exchange](index.html) · [Proof map](MAP.md) · [Tree](common/tree.json) · [Rust](rust/tree.rs)

## Human notes

A supplier reports changes to the drawing, finish and delivery date. A buyer depends on a subset of those three terms. They need to tell the public whether the lists overlap. A four-bit protocol already keeps at least two possible pairs behind every clear result. What would buy a third?

**Three compatible pairs behind every clear result is the best possible guarantee on three terms.** Lean and Rocq prove the ceiling and check a concrete tree using at most six transmitted bits. Separate finite searches in Rust and Python find that no tree of depth five achieves it.

## Try the rows

The initial row 110 and column 001 give the public exchange 10001. The same exchange results from 000 against 001 and 010 against 001. All three pairs are clear. Notice that the buyer’s list is fixed. Keeping alternatives for the pair does not guarantee individual privacy.

Choose the conversation 11010 from the row of clear paths. Two choices on each side remain, giving four possible pairs. Then start again and step through the bits. Until a leaf is reached the viewer’s public panel shows only the common upper limit on length. The highlighted actual input is part of the operator’s demonstration. The listener gets the public exchange alone.

## Why there cannot be a fourth

Fix n terms and require an exact public binary decision tree. Each bit is a deterministic function of one party’s list and the public history. Suppose each clear transcript has at least m distinct n-term input pairs consistent with it.

* There are 2^n complementary pairs. Every term belongs to precisely one side. They all return clear. No two can share a public path. Otherwise crossing the supplier from one pair with the buyer from the other, in one order or the reverse, would force a conflict on that same clear path.
* Those 2^n different paths need at least m different pairs each. Pairs on different paths cannot coincide.
* There are only 3^n possible clear inputs. At each term the permitted choices are neither, supplier only or buyer only.

So **m × 2^n ≤ 3^n**. The proof actually injects the requested witnesses into a ternary code and uses the earlier run-name capacity theorem. With three terms, four alternatives on eight paths would demand 32 pairs. There are only 27.

## A witness for three

The tree has 19 leaves. Its eight clear leaves have group sizes 4, 3, 3, 3, 3, 4, 4 and 3 in lexicographic order of the public bits. Its remaining eleven leaves flag conflicts. The proof supplies three distinct compatible pairs for every clear leaf, including those with a fourth possibility. It never counts repeated copies of one pair.

The [tree file](common/tree.json) represents a leaf by a Boolean, or a branch by an array. Its elements are speaker A or B, a subset of the eight lists written as a mask, the zero child and the one child. A is the supplier and B the buyer. A list numbered j causes the speaker to send 0 if bit j of the mask is set, otherwise 1. A leaf marked true means clear. The protocol is public before any inputs are chosen.

## How the finite searches work

Any current public history restricts possible inputs to a rectangle of supplier and buyer lists. There are 255 nonempty sets on each side and 65,025 such rectangles. At a mixed rectangle, a useful next bit partitions one of the two sides into nonempty sets. A bit constant on a rectangle could simply be removed. For a fixed minimum number of clear alternatives, the depth of a split is one plus the larger child depth. Minimize that number over all splits. Stop at any conflict-only rectangle. Stop at a clear-only rectangle when enough pairs remain, otherwise no further division can help.

The Rust executable tabulates those minima bottom up. A second Python calculation asks whether the desired guarantee fits a fixed budget, working from the root down. It excludes five and constructs feasibility at six. These calculations inspect the finite three-term protocol model.

| Minimum pairs per clear observation | Least worst-case bits on three terms | Basis |
| ---: | ---: | --- |
| 1 | 4 | Earlier communication bound and finite search |
| 2 | 4 | Earlier opposite-list construction and finite search |
| 3 | 6 | Tree verified in both provers, five excluded by the finite searches |
| 4 | Impossible | General counting ceiling |

## Reproduce the exhibit

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/tree.rs -o "$scratch/third"
"$scratch/third"
~~~

The first four output rows give minimum depth for the requested floor, with 99 denoting impossible. Each of the remaining 64 rows shows supplier mask, buyer mask, public bits in order, and verdict (1 for clear).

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

The full depth exclusion has a computational receipt. A short mathematical obstruction to depth five would sharpen the story. A separate practical question remains. If an auditor publicly names an example known to be different from the actual pair, how much of this ambiguity survives?
