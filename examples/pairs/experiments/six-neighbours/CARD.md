# Six neighbours

[#053](../../../../peachedex/guide/053.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**A group of possible originals may each have made one copying error. How many originals must we check together?**

One common binary file. One shared blank and one visible error per row in the main theorem. Other blank caps are separate controls. Every subset of each listed population including the empty one.

[Python](check.py) · Generate every admissible file. Sum its contributions over subfamilies and trace a smallest failing deletion.

[Rust](reader.rs) · Choose holes for each family. A visible centre is at most one change from the first row. Test these neighbours, then visit families by size to retain minimal failures.

**Shared inputs** · Equal width, one common set of visible positions, individual visible error budgets, row order, file numbering and canonical tie rule.

**Match** · Six suffice and are needed at one blank. The original ten rows have four minimal failures larger than pairs, each of size four. Two blanks can require eight.

The formal theorem covers one common blank. The eight- and ten-row controls change the budget. A shared file only shows compatibility. It cannot identify a particular source.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py six-neighbours
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
