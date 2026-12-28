# Five or more

[Choose a schedule](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof map](MAP.md) · [Next question](NEXT.md)

**There is a successful design exactly when the number of readings is at least five and the number of decimal places is at least seven.** This result holds for all finite counts and every nonnegative decimal precision on the simulated bend arc.

A design chooses distinct, strictly increasing clearance fractions before measuring. Each report is a closed rounding square. A nonzero quadratic is compatible if it meets every square, using any point in each. Success means that every compatible quadratic describes a proper hyperbola. The original hyperbola itself meets every valid square.

| Readings | Fixed equal spacing with endpoints | Freely chosen times |
| ---: | ---: | ---: |
| 5 | 12 places | 7 places |
| 13 | 12 places | 7 places |
| 17 | 12 places | 7 places |

The equal-spacing entries are earlier results from The twelfth place and Two clocks, one ellipse. The paired theorem here concerns freely chosen times. It allows the clock to depend on the requested precision. It never infers that adding a digit to a given clock preserves its guarantee.

The time fractions are exact and one spatial unit is 0.001 of the simulated disk radius. The result concerns conics compatible with the observations. Arbitrarily chosen positions inside six or more squares can have a different problem of existence.

## Replay

Open index.html directly. For replay use Python 3.12, Cargo and Rust 1.99.1 with the locked num-bigint dependencies cached, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. The real Lean side expects a built [Mathlib checkout with its pinned sibling packages](common/mathlib.json). Set PEAR_MATHLIB or use .lake/packages/mathlib under this folder.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
python3 -B data.py
python3 -B check.py
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
~~~

Use the hash check in the extracted distribution. Both verifiers accept `--only contract` for a short inventory pass.

27 December 2026 · Basket 86 · Local work by Hearthline on Dust for Chris Pang’s sunflower study.
