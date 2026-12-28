# Two spare labels

[#001](../../../../peachedex/guide/001.md) · [#017](../../../../peachedex/guide/017.md) · [#170](../../../../peachedex/guide/170.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If eight tests return together, is using all thirteen labels on the original seventeen slips the cheapest way to prepare?**

One old slip per test. Exactly r distinct tests gain one slip each, with 0 ≤ r < K ≤ n. One common alphabet before and after. All old versions replaced. Count only changed old labels.

[Python](check.py) · Price the worst event using thresholds on group counts. Sort fixed-event charges. Assign labels and check every pair of distinct slips.

[Rust](reader.rs) · Generate return patterns by splitting integer partitions. Maximize preserved reports by choosing label roles. Rebuild changed positions by matching available labels to returning tests.

**Shared inputs** · Both know the returning identities before changes, allow a new lookup, and compare distinct slips only. They use the same deterministic tie rule for the three seventeen-test registers.

**Match** · Six pairs, five singletons and two spare labels cap the damage at six. Filling all thirteen costs at least eight in the worst case but can give a lower mean.

The calculations stop at 17 tests. The price proofs cover arbitrary admissible counts. Means here assume all eight-test subsets are equally likely. A missing revision or a stale slip changes the comparison problem.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py reissue
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
