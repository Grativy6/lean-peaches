# Is this return late?

[#021](../../../../peachedex/guide/021.md) · [#171](../../../../peachedex/guide/171.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If the only answer is late or allowed, what can we forget? Do the last two offers mean the last two distinct IDs?**

Exact, deterministic, no reset. Stop on first violation. Zero through six named IDs and positive widths through five. Seventeen-ID counts are separate formula evaluations.

[Python](check.py) · Keep the raw suffix and the seen set. Explore each reachable state. Refine by future answers and find shortest distinguishing continuations by following the first split.

[Rust](reader.rs) · Generate feasible timer vectors directly. Use the clock rules for successors and symbolic views for the depth partitions. Test candidate continuations in length and letter order.

**Shared inputs** · The same two recency rules, input alphabet, halt convention and one state-numbering format. Neither route measures time on a real clock.

**Match** · Four IDs, width two, two future offers. Both give 43 classes, but only the distinct-ID rule separates AB from AC that early. At full depth there are 81 versus 47.

Raw searches stop at six IDs. The 17-ID, width-one minimum is also proved in both languages. Other large counts use the counting argument.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py late
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
