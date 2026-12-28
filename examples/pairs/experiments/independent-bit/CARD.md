# A fresh position

[#053](../../../../peachedex/guide/053.md) · [#150](../../../../peachedex/guide/150.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Which decisions survive repeatedly reading a permanently bad position?**

Ten classified rows, four Gen 1 starts. Fixed assignments of trusted, ordinary or unused positions. Error and erasure budgets on distinct ordinary positions.

[Python](check.py) · Recover ten rows by subset sums and generate actual shared transcripts. For block starts use the normalized column classes after validating every raw bit.

[Rust](reader.rs) · Use the ten given rows. Read all four unbounded decimal starts digit by digit. Compare actual differences position by position and charge an erasure or two-sided error budget.

**Shared inputs** · Original classifications as premises, least significant bit numbered zero, a fault counted once per physical source and a separate trusted path.

**Match** · Three trusted readings can protect the limit with one bad sensor. Naming the row requires four.

A mathematical channel model. The candidate sets and their decisions are fixed. Trust and physical independence must be established outside the reader.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py independent-bit
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
