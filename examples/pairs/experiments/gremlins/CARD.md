# How many gremlins?

[#019](../../../../peachedex/guide/019.md) · [#023](../../../../peachedex/guide/023.md) · [#200](../../../../peachedex/guide/200.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Which exact whole-word counts can appear when every blurred character can change independently?**

Exact case. ASCII word characters. All masks of a 15-cell page, short pages up to eight cells, chains of 2 to 13 words and overlapping periodic examples. One separate scalar audit.

[Python](check.py) · Read tokens from left to right with a state for an unfinished word and a bit for every count. Price a negative explanation by testing all subsets of broken joins.

[Rust](reader.rs) · Pack compatible windows starting on the right. Count the uses of each hidden position. Compute minimum explanations and their multiplicities by extending a path.

**Shared inputs** · Same word rule, one character per blank, no link between replacements. Only the designated starts count as quotes in the separate conflict exercise.

**Match** · At three copies with both joins blurred, 0, 1 and 3 matches are possible. Two is impossible. Giving the third word a private blurred letter instead restores all four counts.

A literal substring search, a shared correction across blanks or length-changing edits may give different answers. The conflict comparison uses linked rows, unlike unrestricted quote menus.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py gremlins
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
