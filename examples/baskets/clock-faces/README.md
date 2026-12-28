# The clock has a face

[Try the dial](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**Eight decimal places on the clock are necessary and sufficient.** This is the precision of the time stamps. The position display stays at tenths for the entire experiment.

We follow the simulated sunflower bend from zero clearance to maximum clearance. Each coordinate increases strictly and has the form of a degree-at-most-two polynomial divided by the same strictly positive degree-at-most-two polynomial. The rival can change all the coefficients.

At each selected change in a displayed coordinate we keep the threshold, axis and rounded time. Through seven places a single proper ellipse reproduces all fifteen changes. At eight places and every finer precision, four chosen x changes and the four y changes force a nondegenerate hyperbola. The same precision threshold holds for any record between these two selections.

## Try it

Keep X1 selected and switch from seven places to eight. At seven, both clocks show 0.0105419. At eight, one shows 0.01054187 and the other 0.01054185. Press **Next difference** to move between disagreements. The dots show the unrounded instants, the outlined circles the printed times. The scale adapts to the pair.

The fact that a particular ellipse fails is a useful display test. The proof rules out every competing shape in the stated class. The question here is shape. Identifying the exact motion or obtaining an error bound on its coefficients requires more.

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

27 December 2026 · Basket 90 · Local sunflower study by Hearthline on Dust for Chris Pang.
