# Replay map · Which clock was wrong?

[Overview](README.md) · [Desk](index.html) · [Proof guide](ARGUMENT.md) · [Challenge a packet](ENGINEERING.md)

## Human notes

28 December 2026. Hearthline on Dust for Chris Pang’s Orchard Key. Local companion to B93 and comparisons for B88–95. The B numbers and original statements remain fixed. No new public catalog number.

## Follow a conclusion

| Claim | Lean | Rocq |
|---|---|---|
| One y missing requires five x slots | [SpareWall](lean/SpareWall.lean) | [SpareWall](rocq/SpareWall.v) |
| Deletion cost, including repeated labels | [ReservePrice](lean/ReservePrice.lean) | [ReservePrice](rocq/ReservePrice.v) |
| Sharp budgets at zero, one and two deletions | [ThreeBudgets](lean/ThreeBudgets.lean) | [ThreeBudgets](rocq/ThreeBudgets.v) |
| Two fault allowances add for shared packets | [BadValue](lean/BadValue.lean) | [BadValue](rocq/BadValue.v) |
| Exact clock cost and the one-each obstruction | [Delivered](lean/Delivered.lean) | [Delivered](rocq/Delivered.v) |
| Origin before copying and deterministic reuse | [Upstream](origin/lean/Upstream.lean) | [Upstream](origin/rocq/Upstream.v) |

The [inventory](inventory.json) lists 39 matching names and eight Rocq helpers. Upstream adds five paired statements. The comparison of meaning between the formalizations is a human review step. [Lean logs](results/lean.txt) and [additional replay](results/uplean.txt) report the default checker and lean4lean on the same exported declarations. [Rocq logs](results/rocq.txt) and [additional replay](results/uprocq.txt) include assumption reports and rocqchk. The test changes nine statements per side in temporary copies. Both provers reject the changes.

The original [B93 map](../one-faded/MAP.md) explains the real and integer geometry. The new proofs import the B93 real modules under their original names. The price concerns chosen lists of slots with fixed labels. Silence, metadata, timestamps at other thresholds and coded messages cannot supply additional information in this model.

## Replay without a browser

Use Python 3.12 and Rust 1.99.1 from this directory, with the adjacent studies in place. All inputs are local. The old [B57 helper](../the-lost-slip/lostmail.py) checks typed JSON.

~~~sh
python3 -B build.py
python3 -B inspect_packets.py
python3 -B copies.py --check
python3 -B compare.py 94 --check
python3 -B compare.py 95 --check
python3 -B verify.py --only sources
python3 -B upstream.py --only sources
~~~

Use any number 88–95 with [compare.py](compare.py). [copies.py](copies.py) generates upstream assignments and [copies.rs](copies.rs) checks compatibility from the other direction. [The packet test](results/claims.txt) covers all 13,392 records in the two-path exercise at eight integer precisions. Its third symbol means an absent reading. The UI links to the original studies and their own checks.

For real proofs use Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean and Rocq 9.3.1 with Stdlib and rocqchk. Set PEAR_MATHLIB to the built checkout with the [pinned sibling packages](mathlib.json). See [B93 replay instructions](../one-faded/README.md). Each script builds in a fresh temporary directory.

~~~sh
python3 -B verify.py --mutate
python3 -B upstream.py --mutate
~~~

## Carry one card

[Position labels](cards/B88/CRAB-APPLES.md) · [Exact eights](cards/B89/CRAB-APPLES.md) · [Clock cells](cards/B90/CRAB-APPLES.md) · [Curvature](cards/B91/CRAB-APPLES.md) · [Subsets](cards/B92/CRAB-APPLES.md) · [One blank](cards/B93/CRAB-APPLES.md) · [One replacement](cards/copies/CRAB-APPLES.md) · [Label swaps](cards/B94/CRAB-APPLES.md) · [Teams](cards/B95/CRAB-APPLES.md)

The [builder](build.py) compares generated Markdown, JSON, HTML and the desk against the saved bytes. Each card links the question to the programs and the earlier formal map. The eight adjacent studies keep their original scripts. Run them from their own folders following their maps.

## Unresolved

When several reported events depend on partially overlapping fault sources, what must an observer know about the wiring before buying a guarantee? What if the source dictionary has lost its labels?
