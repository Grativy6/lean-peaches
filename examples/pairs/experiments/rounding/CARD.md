# Still 30?

[#002](../../../../peachedex/guide/002.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Does a display of exactly 30 mm settle the promised three-centimetre error?**

1–10 ticks per millimetre. One sample every 1/36 tick throughout the attainable signed interval. Nearest ties round up after taking the magnitude.

[Python](check.py) · Compute the Lagrange weights at the target. Interpolate between the two sharp endpoint errors with fractions. Round the exact magnitude.

[Rust](reader.rs) · Pick a bounded extra reading and a residual circle coefficient. Evaluate the scaled quadratic at (3,1,1) using integers. Compare remainders.

**Shared inputs** · Quadratic error model, circle and extra measurement, same units, sample mesh, display convention and threshold. Shared harness and serialization.

**Match** · All 106,160 records agree. The boundary display hides 17 excessive sample values at each resolution.

Only these grids were enumerated. The paired proofs use the original real interval theorem for every integer precision and all feasible errors.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py rounding
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
