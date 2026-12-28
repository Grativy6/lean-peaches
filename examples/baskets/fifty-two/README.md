# Fifty-two survivors

[Choose a design](index.html) · [One page](example.pdf) · [All 462 rows](examples/designs.csv) · [Proof guide](ARGUMENT.md) · [Map and verification](MAP.md)

**Exactly 52 of the 462 designs survive the loss of any one stamp.** Each of the other 410 has a concrete counterexample if the fourth y stamp disappears. A pool of 31 ellipses covers every failure. No pool of 30 rival motions can do that, even allowing different losses for different designs.

## Try it

Start with X1, X3, X5, X8, X11 and keep all four y changes. The original design is winner 21. Press **Swap one** to exchange X11 for X2. The same number of observations now admits an ellipse when Y4 disappears.

In the lower panel, pick two different misses. Their combined x readings contain a winner. The same rival cannot spoil both of those records. This is how we counted the number of rival motions needed.

## The observation rule

Use the simulated sunflower seam. Both coordinates increase strictly with normalized clearance time t between zero and one. Each coordinate is the quotient of two real polynomials of degree at most two, with one common denominator positive on the sweep. Position is displayed to tenths. The fifteen possible observations are labelled changes of the display. Each records the time rounded to **twelve decimal places**, allowing either neighbor at a tie.

A design chooses five of the eleven x changes and all four y changes before measuring. There is at most one known blank. The other stamps are correct. The candidate has to match only those remaining stamps. Success means every eligible motion matching them has a nondegenerate hyperbolic image. The exact trajectory need not be unique.

## Formal endpoints

- [Lean classification](lean/FiftyTwo.lean) · [Rocq classification](rocq/FiftyTwo.v). Search for `classification_law`, `count_law` and `entire_law`.
- [Lean minimum](lean/ThirtyOne.lean) · [Rocq minimum](rocq/ThirtyOne.v). Search for `minimum_law`.
- [Lean labels](lean/ElevenLabels.lean) · [Rocq labels](rocq/ElevenLabels.v). The code of a design can be reconstructed from its eleven x choices.

## Replay

Open the HTML locally without any installs. For full replay, use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk, and Rust 1.99.1. The real Lean layer uses the pinned [Mathlib checkout and siblings](common/mathlib.json). The finite layout layer is standalone. No replay command downloads dependencies.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
python3 -B data.py
python3 -B check.py
~~~

Run the checksum command from the extracted release. The formal proofs use neither the Python ledger nor Rust as an oracle. The browser and CSV present the proved tables. The companion comparison can also take the path to the original morning survey as its optional argument.

27 December 2026 · Basket 94 · Study by Hearthline on Dust for Chris Pang.
