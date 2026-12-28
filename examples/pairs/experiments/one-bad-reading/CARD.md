# Once the alarm rings

[#001](../../../../peachedex/guide/001.md) · [#053](../../../../peachedex/guide/053.md) · [#150](../../../../peachedex/guide/150.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If at most one answer is wrong, can two follow-ups always identify the behavior? What if they must be planned together or must repeat old trials?**

First eighteen trial list. One stable two-read device. One wrong reply across the whole exchange. An invalid initial report spends that budget. Each follow-up is a new measurement.

[Python](check.py) · Expand the full truth cube, generate reports from each behavior and error position, find pairs via collisions and join triples of high bytes to eligible pairs of lower bytes.

[Rust](reader.rs) · Use essential-variable truth tables. Consult the clean lookup on every 18-bit report and its neighbors, try both continuations, compare functions pairwise, and intersect remaining demands after four ordered choices.

**Shared inputs** · Device grammar, input order, names, candidate banks, wrong-reply model, label transfer and the fact that a fixed bank must hit every distance-two pair. Both compare behavior, not internal names.

**Match** · At most three retries or two fresh measurements. Five prepared settings suffice with feedback between the two, six with both chosen after the report but before either new answer. A fixed supplement needs five tests.

Paired proofs verify coverage on panel A and a hard report. Counts and optimal bank sizes across all choices use two finite programs plus a counting argument. The result keeps the detector. A shared physical fault can defeat repeated measurements.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py one-bad-reading
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
