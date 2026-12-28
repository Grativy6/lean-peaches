# The sixth point

[Break a fit](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proofs](MAP.md) · [Next question](NEXT.md)

**Five arbitrary points always satisfy a nonzero equation of degree at most two. Six boxes with any interior always allow a choice of one point from each that defeats every such equation.**

The six boxes can be tiny. They may overlap. They can even be identical. The proof gives a choice using just six marked positions in each box.

Try **Parabola → Find a miss**. Remove point 6. Then switch to **One box** and find a miss again. Exactly 720 of the 46,656 ordered selections succeed when the six sets of marks coincide.

## What this means for the sunflower

A conic can meet every box. That means there exists a choice of one point in each box lying on it. For six positive-area rounding squares there is also a different choice that lies on no conic at all. Both statements apply at once. It matters who chooses the points.

A nonzero equation may describe a proper conic or a degenerate one. The five-point guarantee by itself does not classify the fit. That step used the extra geometry in the previous studies.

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

Use the checksum command in the extracted archive. The integer ranks in the experiment and the general proofs are separate checks.

27 December 2026 · Basket 87 · Local sunflower study by Hearthline on Dust for Chris Pang.
