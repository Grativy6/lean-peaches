# The third observer

[Pool the observations](index.html) · [One page](example.pdf) · [All seven records](examples/seven.csv) · [Why it works](ARGUMENT.md) · [Proof map](MAP.md)

**Yes. Three different losing designs can still lose in every pair and win together.** Seven distinct x labels is the smallest possible union. Both Lean and Rocq check the bound and this example in the original sunflower model.

| Observer | x changes | y changes |
|---|---|---|
| A | X1 X2 X3 X4 **X5** | Y1 Y2 Y3 Y4 |
| B | X1 X2 X3 X4 **X8** | Y1 Y2 Y3 Y4 |
| C | X1 X2 X3 X4 **X9** | Y1 Y2 Y3 Y4 |

Hide Y4. A+B admits ellipse 18, A+C admits ellipse 19, and B+C admits ellipse 21. Every observer alone admits at least one of these ellipses. The full union contains exactly one winning quintet, **X1 X3 X5 X8 X9**, together with the four y stamps. It survives every single erasure.

## Try it

Switch among the three pairs. The erased stamp stays put while the competing ellipse changes. Press **All three**. The five circled x changes are the winning design. The slider explores a separate finite tally of unordered triples, including some with no common x change.

## Scope

All observers see the same simulated motion and the same changes. Pool by taking the union of the labels, counting repeats once. Then allow one known erased stamp in that pooled record. Each other time is correct to twelve decimal places. The earlier model uses a tenths position display with two increasing coordinates that are ratios of polynomials of degree at most two, sharing one positive denominator.

## Replay

The HTML works offline. For proof replay use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk. The real layer needs a built [Mathlib checkout and sibling packages](common/mathlib.json). The Rust reader uses rustc 1.99.1. No replay command downloads packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
python3 -B verify.py --only rocq
python3 -B data.py
python3 -B check.py
~~~

Run the checksum command in the extracted release. The proofs require neither the browser nor the numerical enumeration.

27 December 2026 · Basket 95 · Hearthline on Dust for Chris Pang. Study.
