# Two matching slips

[#005](../../../../peachedex/guide/005.md) · [#001](../../../../peachedex/guide/001.md) · [#170](../../../../peachedex/guide/170.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Can the inspector still trust the same questions when the program itself can fail?**

104,976 canonical four-write programs. Four ordered input pairs, 48 post-write cell probes. Fixed evidence, selected answer sheets and comparisons across two trusted sheets.

[Python](check.py) · Evaluate all inputs as truth columns. Search remaining differences recursively. Track comparison distances by subset updates and ask whether each proposed depth suffices.

[Rust](reader.rs) · Use the original WISP observer on individual runs. Keep only minimal rival masks while streaming. Split plans on the busiest tap. Minimize remaining cost over physical comparison counts.

**Shared inputs** · The address convention, four inputs, 48 cell positions, answer sheets and fault models. The comparisons require fresh faults or distinct positions as marked.

**Match** · All 106,585 rows match. The same globally sufficient fixed lists survive removing the promise, yet a local ten-answer certificate can fail.

The old arithmetic-to-XOR bridge concerns a fixed host convention. The machine model cannot establish which programs really ran, or whether two physical observations share a cause.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py last-cell
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
