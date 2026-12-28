# How many rounds?

[#064](../../../../peachedex/guide/064.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many questions must go out in a batch? How many ordinary positions have to be available beforehand?**

Read 16 and 49 reliably, with one other physical address allowed to be wrong throughout. Identify the original letter. Only completed batches may inform a later request.

[Python](check.py) · Delete occupied entries. Run forward with interval strides. Group actual prefix observations and count histories. Check the same earlier replies always give the same next batch.

[Rust](reader.rs) · Use occupied ranks, filter possible breakpoints, and count explanations from the received masks. Count each exposed address once per transcript.

**Shared inputs** · Three missing pairs and 17-entry cut, protected pair, one fixed fault, intended answer and the batch designs under test. Both use the same original eighteen positions.

**Match** · Worst ordinary queries for one through four batches are 16, 8, 7, 6. Six is final. Every design needs 18 available ordinary addresses before the trusted answers.

Worst-case round and query guarantees. No measured latency. Counts of remaining explanations are computational. Another fault policy or a different question changes the game.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py by-round
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
