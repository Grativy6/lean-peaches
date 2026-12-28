# Lost or impossible?

[#073](../../../../peachedex/guide/073.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many recipe questions survive miscounts when an impossible recipe and a lost reply give the same blank?**

Three fixed designs. Radius per surviving count. Losses per transcript. Fresh repeats or one use per target. Input profiles through e=11, direct small game search through e=7.

[Python](check.py) · Build actual recipe totals and count their weights. Group questions by full response sets, search the small fixed and adaptive games, then branch on every feasible literal reply in six examples.

[Rust](reader.rs) · Derive counts by reflected binary codes. Use distance thresholds and the closed price formulas. Traverse the example games by recomputing which stories can pay for each transcript.

**Shared inputs** · The same three designs, labeled integer totals, nonnegative replies, independent numerical errors and one loss budget per possible story. Repeated trials are separately chargeable.

**Match** · At five weights, radius two and one loss, a fixed list needs four targets and a tree needs three. At radius one with two losses even all distinct targets can fail. Three fresh readings of 17 succeed.

The general reduction to inventory numbers is a paper proof. The formal price theorem checks a supplied inventory and six concrete catalogs. There is no stochastic or permanent failure model.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py silence
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
