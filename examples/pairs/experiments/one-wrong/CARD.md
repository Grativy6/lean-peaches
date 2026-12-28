# One wrong reply

[#053](../../../../peachedex/guide/053.md) · [#150](../../../../peachedex/guide/150.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Can we spend fewer readings by choosing the next bit after each reply?**

Ten warning winners, two questions. Four block starts, one question. Up to three unmarked errors and one visible blank. Repeats allowed.

[Python](check.py) · Count the winning labels with Pascal sums. Solve the worst-case question game over surviving candidates. Distribute fixed readings by unmet distances.

[Rust](reader.rs) · Construct the rows from the classification. Play an explicit strategy against every permitted reply history. Check disjoint witnesses and fixed plans.

**Shared inputs** · Both rely on the two earlier proofs for the input promises and the four success labels. Each fresh reading can spend one fault.

**Match** · One wrong reply costs 8 adaptive readings instead of 12 fixed on #053, and 5 instead of 6 on #150.

Permanent sensor faults break the promise. The finite comparison does not reprove the original classifications.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py one-wrong
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
