# Every voice

[Try the petals](index.html) · [Print](example.pdf) · [Proof guide](ARGUMENT.md) · [Formal map](MAP.md) · [Crab Apples card](CRAB-APPLES.html)

**Eight distinct x readings are necessary and sufficient for four indispensable observers.** Every group of three admits an increasing ellipse if Y4 goes missing. Together the four force a proper hyperbola after any single erasure.

All observers keep X1, X2, X4, X6 and the same four y changes. A adds X3, B adds X5, C adds X8 and D adds X9.

Try **A + B**. The pooled x labels are X1 through X6, so the mask is `111111`. The shape still admits a rival. Add the other observers. The full group contains winner 19, X1 X3 X5 X8 X9.

## The general answer

For individually losing observers, a winning team in which everyone is essential fits a budget of b distinct x labels exactly when

~~~text
2 ≤ number of observers ≤ 5
b ≥ number of observers + 4.
~~~

At the minimum, every pair of different rows has exactly the same four x labels in common. Each observer supplies a single private label. This set structure is a sunflower. Among indispensable teams the converse holds as well.

The model uses the same simulated bend, coordinates displayed in tenths and threshold times rounded to twelve places of normalized clearance. Eligible coordinates increase strictly and are ratios of degree-at-most-two polynomials with one shared positive denominator. Combine duplicate labels once. Then erase at most one known stamp. A private label is observed by just one member. It need not be secret.

## The two pairs

Lean and Rocq prove the example and the general result. Python and Rust separately enumerate all minimum teams. [Crab Apples](CRAB-APPLES.md) records what those programs compared. [Create a new card](CRAB-APPLES.html) or use the [blank Markdown version](CRAB-APPLES-TEMPLATE.md).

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

27 December 2026 · Basket 96 · Hearthline on Dust for Chris Pang. Study.
