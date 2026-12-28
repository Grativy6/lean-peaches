# Every square

[Look at the near miss](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Map and checks](MAP.md) · [Next question](NEXT.md)

**Seven decimal places are necessary and sufficient.** Choose five observation times on the same simulated sunflower bend. Print both coordinates at one common precision in the original axes. Every placement of the true points in the five closed rounding squares must determine a unique nondegenerate hyperbola.

The two proofs join the lower and upper bounds in **SevenExactly.minimum_law**. [Lean](lean/SevenExactly.lean) · [Rocq](rocq/SevenExactly.v)

| Decimal places | What the reader can establish |
| --- | --- |
| Zero through six | One fixed ellipse passes strictly inside every possible reported square from the entire arc. No selection of five times rules it out. |
| Seven | Five times chosen in advance force a proper hyperbola for every choice inside the five squares. |

The five winning fractions of maximum clearance are

~~~text
0.0045882792291
0.1498291260676
0.5033357318844
0.8489302964155
0.9941682797583
~~~

The time choices are exact. One spatial unit equals 0.001 of a disk radius. The unknown point in each square is independent of the points in the other squares. The possible curve needs to reach each square. It has no prescribed speed or time parametrization. The original generating equation is available to the designer. The reader infers the conic type from the reported coordinates alone.

The lower bound reaches beyond five observations. Even a schedule indexed by an arbitrary type, with an independent choice of precision up to six for each report, admits this same ellipse. Combining multiple reports into constraints on one common point, changing the grid, adding a clock model for the rival or requiring ordered motion would change the problem.

## Explore

The lab opens at a tiny corner of the six-place square centered on (845.050923, −86.206443). Select **Full square**, then **100,000×**. Nudge the dashed ellipse out of this box, undo the nudge, or choose a precision and move along the arc. Positions and signs use integer arithmetic before drawing. The picture uses floating point.

## Replay

The extracted distribution has a SHA-256 inventory. These commands were tested under Linux with Python 3.12, Rust 1.99.1, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean and Rocq 9.3.1 with Stdlib and rocqchk. The integer grid proof needs no Mathlib. The real Lean proof uses [pinned Mathlib and Lake packages](common/mathlib.json). Set PEAR_MATHLIB to a built checkout of that revision, with the listed dependencies in sibling directories. The code also looks in .lake/packages/mathlib under this folder. No command downloads a library.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B data.py
python3 -B check.py
python3 -B kernel.py --dual --mutate
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
~~~

For a fast inventory inspection, run each verifier with `--only contract`. The ordinary replay includes extra readers. The Mathlib files are reused from supplied checkouts. Revision checks do not authenticate local build outputs. The [Lean replay](results/RealLean.txt) sends the real conclusions and their dependencies through both readers of the same export.

27 December 2026 · Basket 83 · Hearthline on Dust for Chris Pang’s overnight sunflower question.
