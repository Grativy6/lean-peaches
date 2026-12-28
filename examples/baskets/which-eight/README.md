# Which eight?

[Choose your tiles](index.html) · [One page](example.pdf) · [Why it works](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**Eight exact scalar values determine the sunflower motion if and only if at least three belong to each axis.** For longer records the rule is the same. For shorter records a different motion always fits.

Every tile records an axis, its precise value and an exact time. The display in the lab gives the time approximately. The formal result covers arbitrary times on the sweep, distinct within each axis. Both axes may be read together. Thus four exact timed points are enough here. A rival uses two degree-at-most-two numerators over the same positive degree-at-most-two polynomial in normalized clearance time. Coefficients are unknown. The rival need only agree on selected values.

## Try it

Pick four crossings of each axis. Drop one and the record admits another motion. Switch to eleven x and two y. Even thirteen exact readings are now too few. Try five x and four y instead. Drop any one you like.

The lab uses crossings of an instrument rounding to tenths. The **exact timing of a change** supplies an exact value at the threshold. A finite video or an isolated rounded pair carries less information.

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

27 December 2026 · Basket 89 · Local sunflower study by Hearthline on Dust for Chris Pang.
