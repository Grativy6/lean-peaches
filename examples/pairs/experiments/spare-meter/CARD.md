# The spare meter

[#003](../../../../peachedex/guide/003.md) · [#057](../../../../peachedex/guide/057.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How far can the target move if a reading is missing, or if one unmarked reading is arbitrary?**

Five fixed meters B,C,D,E,U. One movable meter for one loss, two for one unmarked fault. Unit error on every good reading. Positions chosen before the fault.

[Python](check.py) · Solve transfer equations on surviving sites using the original six monomials. For grids, narrow the possible gaps and intersect two integer intervals.

[Rust](reader.rs) · Recover through the intersection of two chords. For grids, try every left tick and maximize a concave slack over right ticks.

**Shared inputs** · Same fixed quadratic, allowed locations, labelled slots, common denominator convention and interpretation of the two budget tests.

**Match** · 15,337 identical rows. The smallest common grid meeting 1154 costs 1153 divisions. Beating it takes 3395.

The finite readers do not optimize over real placements. Both proof assistants verify the continuous thresholds and the five-grid list.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py spare-meter
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
