# Seven changes

[Choose six readings](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**A budget of at least seven events and a clock with at least eight decimal places are necessary and sufficient** to choose a successful subset of this bend’s fifteen tenths changes.

The goal is to force a proper hyperbola. A successful choice excludes a collapsed line too. Each retained event is an axis, a threshold and the rounded time at which the coordinate crosses it. An omitted event contributes no constraint. The observer knows the motion is strictly increasing in both coordinates. Each is a quotient of polynomials of degree at most two in clearance time with one shared denominator, positive throughout [0,1].

## Try it

Choose three times per axis. The second path is a parabola through the exact selected values. The two charts show its difference from the original coordinate, magnified separately. You can use different times for x and y. Remove a point and an even simpler straight path becomes possible.

Switch to **Seven changes**. The same three horizontal and four vertical thresholds work at every clock precision from eight onward. At seven places the earlier ellipse passes even the full fifteen observations.

## Replay

Use Python 3.12, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. The Lean real layer needs a built [Mathlib checkout and its sibling packages](common/mathlib.json). The algebraic identities need no Mathlib. No command downloads packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
python3 -B data.py
python3 -B check.py
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
~~~

Use the checksum command in the extracted archive. The finite timing calculations are controls for the universal real-time argument.

27 December 2026 · Basket 91 · Local sunflower study by Hearthline on Dust for Chris Pang.
