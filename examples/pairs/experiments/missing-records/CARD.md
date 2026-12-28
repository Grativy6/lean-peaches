# Missing records

[#021](../../../../peachedex/guide/021.md) · [#007](../../../../peachedex/guide/007.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If one entire record disappears and a surviving answer can be wrong, what does one more start buy?**

Legal fixed inputs, fixed switches, aligned replies. Three two-bit records for literal reports. Plans use 2 to 19 IDs, s from 0 to 4 and d from 1 to 9. The mixed frontier uses d=3, s positive.

[Python](check.py) · Generate possible damage on all-zero slips and translate visible replies. Build paths by midpoints and offsets. Inspect legal recency and remove the largest episode counts.

[Rust](reader.rs) · Read every printed slip independently against both possible sources. Test caps. Run two numbered machines, one keeping and one forgetting, to locate each disagreement.

**Shared inputs** · Same labelled replies, budgets across surviving rows, layers, order, and cost model. Different tests of where the switches are read. Neither side prices a lost input.

**Match** · With 17 IDs and a missing record plus a wrong answer, each extra start saves 47 offers from start 17 through start 34. The global minimum is 2754. Two plans with 28 offers can have opposite guarantees.

The counts prove agreement only on the recorded cases. The general argument uses a separate construction and checked lower bounds. No episode length limit or change of policy.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py missing-records
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
