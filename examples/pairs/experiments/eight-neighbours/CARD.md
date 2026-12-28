# Eight neighbours

[#053](../../../../peachedex/guide/053.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many originals can be indispensable to expose failure with two common blanks and one possible error per row?**

All four-bit families. Normalized tests of two named rows at distance four, outside-position assignments, a six-bit triple and a change-of-reference test.

[Python](check.py) · Find absent projections and work with directed pairs of visible positions. Generate partitions recursively and test centres next to the first original. Apply every column permutation and reversal.

[Rust](reader.rs) · Generate concrete files, enumerate possible signature sets recursively and expand positions by assigning labels. Count all deletion cases and normalize by translating candidate roots to zero.

**Shared inputs** · Binary alphabet, common hidden positions, per-original error budget, two distinguished rows in the reduction. The scope reduction and shape equivalence require human review.

**Match** · Eight suffice and are sharp. All 24 minimal failures of size eight on four bits have the same shape. Keeping the reference rows fixed can falsely make a larger group look minimal.

Lean and Rocq establish the width-independent eight bound, the reduction above seven and the reference control. The finer shape census uses a human reduction and finite computation.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py eight-neighbours
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
