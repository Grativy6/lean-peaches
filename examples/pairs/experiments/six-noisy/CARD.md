# Six noisy readings

[#003](../../../../peachedex/guide/003.md) · [#057](../../../../peachedex/guide/057.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Where should a sixth meter go when all six reports can be wrong by one unit?**

One fixed homogeneous quadratic on real triples. Five fixed circle points and a movable sixth in the filled disk. Grid spacing 1/20 in x and y for the comparison.

[Python](check.py) · Solve the six equations for interpolation weights as exact fractions. Add absolute weights and keep their signs.

[Rust](reader.rs) · Use six explicit quadratic forms and evaluate all 64 signed corners of the report box. Keep the largest target and the signs fixed at every maximum.

**Shared inputs** · Same points, monomial order, plane, fixed error class and independent absolute bounds. Neither computation validates a real instrument.

**Match** · 1,181 identical sites. The best location is the midpoint of C and E, with sharp amplification 493/5.

The grid alone cannot certify the continuous optimum. Lean and Rocq prove uniqueness on the entire filled disk for equal unit errors.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py six-noisy
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
