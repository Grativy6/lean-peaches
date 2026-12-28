# One missing record

[#006](../../../../peachedex/guide/006.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**When does a lower pair-disagreement score survive any one missing position or context?**

The two final-pass cohorts, 20 writers each, 126 positions, 86 exact five-token contexts. Every single deletion type.

[Python](check.py) · Read the 86 groups in both proof files. Subtract within-bin squares from 400 and halve. Remove the exact contribution from the two weight coefficients.

[Rust](reader.rs) · Read the 126 vote vectors. Compare every unordered pair. Delete the first position or its whole context, then recount first and repeated contributions.

**Shared inputs** · Same retained final snapshots, context equality, cohort roles, order of first appearance and omission convention. Recorded observations are held fixed.

**Match** · Across all 173 rows, both readers agree on every count.

Conditional on the recorded votes. Deleting a scored result does not model retraining or changing future contexts. Agreement alone does not measure accuracy.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py repeat
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
