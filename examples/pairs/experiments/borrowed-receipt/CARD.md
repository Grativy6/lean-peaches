# The borrowed receipt

[#020](../../../../peachedex/guide/020.md) · [#030](../../../../peachedex/guide/030.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**What if every relay has a price? Can a desk claim a receipt that has no funded source?**

One selected witness, directed supplier links, nonnegative integer charges and whole local tables. Compare unconstrained and budget-monotone tables, with and without knowing which desks have originals.

[Python](check.py) · Enumerate every local solution then extend one budget level at a time. Rebuild the two Gen 1 control families and try subsets of charged edges for each graph.

[Rust](reader.rs) · Take shortest paths from actual receipts and free cycles. Enumerate unions of downstream closures. Independently test the backward stopping time and price repairs by vertex orders.

**Shared inputs** · Desk identities, arrow direction, finite enumeration sizes, edge alphabet, one witness key and inclusion meaning of a yes. No external service or testimony is modeled.

**Match** · Both old answers can stay yes when a single charge moves from the exit to the return. C loses its unsupported yes. The exact worst backward depth is n times (budget plus one). A placement preserving every budget before knowing the sources exists iff no distinct desks can reach each other both ways.

The paired proofs cover arbitrary finite closed desk bounds and natural charges. The small table counts are computational. A listed edge permits evidence to travel. It cannot certify receipt authenticity or historical delivery.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py borrowed-receipt
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
