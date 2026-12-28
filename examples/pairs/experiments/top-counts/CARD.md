# Six clues for 17

[#073](../../../../peachedex/guide/073.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many exact frequencies at the highest prices determine every possible sorted list of group sizes?**

One independent binary choice per positive group on a private visible sheet. Exact histograms for all 53962 sorted lists with totals 1..33. Separate one-loss tests use a zero in a fixed position.

[Python](check.py) · Group equal sizes, multiply by the number of labeled choices, sort actual reports to find the last tie, project literal zeroed slips onto each chosen reader.

[Rust](reader.rs) · Build counts one weight at a time. Use the general cutoff formula and test prefix classes. Use complementary pairs and a separate comparison of positive disagreements for any-position readers.

**Shared inputs** · Same positive integer weights, price order, group spacing rule and loss budget. Positions are known. The outputs are deterministic assignment counts, not statistical samples.

**Match** · For 17 with five groups and repeats allowed, the first six counts suffice and five can fail. With one loss and unknown group count, identical halves can hide the middle at an even total.

The sharp clean prefix is different from the cheapest choice of positions. The selected-position search at fixed group count is finite. Recovered sizes do not name the groups or identify individual quotes.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py top-counts
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
