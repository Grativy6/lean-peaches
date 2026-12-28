# One decoder for all

[#111](../../../../peachedex/guide/111.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**After renaming the drawers, how many complete word lists agree with fixed words, one progressive decoder, a whole-word decoder or private decoders?**

Divisibility of the partial binomial sum through 46. All ten pairs of depths 8 to 12, zero to six extra bits. A score counts pairs of drawers with identical translated sets.

[Python](check.py) · Use exact integer sums and the last binomial coefficient. Search for maximum weight among compatible pairs of nested or disjoint word sets, with a common-prefix constraint for progressive decoding.

[Rust](reader.rs) · Walk Pascal rows modulo 4096. Split both binary trees for progressive translation. For whole words refine the paired cells of two partitions and backtrack only where every piece has the right size.

**Shared inputs** · Both use the low bits first, one full period per depth, unordered sets and drawer bijections or partial matchings. Both classify agreement by equality of the complete word sets.

**Match** · Depths 9 and 11 both give 59 after one bit. With four new bits the four scores are 42, 43, 44 and 48.

The search stops at six bits. Extending to all larger widths uses the written cylinder argument. These are divisibility tests, not assertions of new powers of two.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py decoder
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
