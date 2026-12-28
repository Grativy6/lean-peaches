# All four

[Choose events](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**At eight through eleven decimal places on the clock, keep any three or more x changes and all four y changes.** These are exactly the selections that force a proper hyperbola. The sufficient direction also holds at every finer precision.

Among all 32,768 subsets, 1,981 win at each of these precisions. Exactly 165 use only seven readings. Remove one y change and even the other fourteen observations leave a genuine ellipse possible.

## Try it

Pick **Keep fourteen** to expose a rival ellipse. Put the missing y back and remove a different one. The competing motion changes with your choice. Now pick **Keep seven**. Exchange any of its three x events for another.

The display rounds position to tenths, and the time of each labelled change is rounded separately. Unobserved changes contribute no evidence. Time is the fraction of maximum clearance. Both coordinates must increase and have a common positive denominator. Each numerator and the denominator are polynomials of degree at most two. We admit a collapsed line as a possible rival.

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

27 December 2026 · Basket 92 · Local sunflower study by Hearthline on Dust for Chris Pang.
