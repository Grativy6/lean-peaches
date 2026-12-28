# One faded change

[Try a loss](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**Nine time stamps and twelve decimal places on the clock are jointly optimal** when a known blank can replace any one stamp. The goal is to force a proper hyperbola from what remains.

Keep X1, X3, X5, X8, X11 and Y1 through Y4. These are ordinal changes on each axis from the start of the sweep. At twelve clock places and above, all nine choices of the lost stamp work. At eleven places even all fifteen changes fail the guarantee. No precision protects against every pair of losses.

## Try it

Erase Y1 at twelve places and switch to eleven. Try losing an x change instead. Then lose Y1 and Y2 together. The observer knows which stamps are missing. A wrong value in an unknown position is a different problem.

Position is printed to tenths. The retained evidence consists only of labelled threshold changes and their independently rounded times with either nearest label admitted at a tie. Time is the fraction of maximum clearance. Both coordinates increase and are ratios of polynomials of degree at most two with one shared denominator positive throughout the sweep. A collapsed line is a valid rival.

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

27 December 2026 · Basket 93 · Local sunflower study by Hearthline on Dust for Chris Pang.
