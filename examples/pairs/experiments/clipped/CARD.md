# The clipped roster

[#027](../../../../peachedex/guide/027.md) · [#029](../../../../peachedex/guide/029.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many values does one mark need when lost sales and hidden trials share the same allowance?**

One truthful visible trial required. Positioned blanks. Sales in their original order. Literal d=0 to 6 and N=1 to 6, geometry d through 40 and N through 43, alternative formulas d through 8 and N through 10.

[Python](check.py) · Build all trial patterns and all nonempty disclosures. Count ordered subsequences of a canonical book. Read the change in rates as exact fractions. Test candidate offsets by signed differences.

[Rust](reader.rs) · Start with visible counts, search the rectangle of shortages and compute multiplicity from four binomial coefficients. Count cells in rotated squares. Test candidate marks by complete rectangles.

**Shared inputs** · Same shared allowance, trial positions, examples and target formula. The Rust marks use the same construction with another expression for each phase. The two implementations share a row format and a comparator.

**Match** · At allowance four the mark prices are 5, 8, 11, 12 and then 13. Mark 9 with seven visible sales and two visible passes out of four recovers two lost sales and one hidden failure.

Only the paired proofs cover arbitrary sizes. Distinct marks on a lower witness family do not alone ensure correct decoding. The grids count canonical sales IDs and do not model intent.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py clipped
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
