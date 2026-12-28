# The price of time

[Compare the moving curves](index.html) · [One page](example.pdf) · [Why it works](ARGUMENT.md) · [Formal map](MAP.md) · [Next question](NEXT.md)

**One decimal place determines the whole motion under a particular clock rule.** Integers alone admit a different, strictly increasing trip on a proper ellipse.

The rule is that both coordinates have the form

~~~text
x(t) = P(t)/D(t)       y(t) = Q(t)/D(t)
~~~

where P, Q and D have degree at most two, and D is positive throughout [0,1]. The coefficients are unknown. The same clock and the same denominator apply over the entire sweep.

The record is synchronized at **every real time**. This includes arbitrarily precise timing of the changes. A candidate need only share one possible nearest display with the true position at each instant. The proof does not require the instrument to print two values at a tie. A finite video or a finite set of rounded samples alone supplies less evidence.

## Try it

Stay at integer precision and visit both transitions. The true hyperbola and the displayed ellipse move at different speeds while printing the same coordinates. Switch to tenths. Eight highlighted crossings, five x and three y, suffice to recover both exact coordinate functions under the stated rule.

The result contrasts with the earlier continuous-motion experiment. When the rival can adjust its speed separately inside every cell, six places still leave a live ellipse. The single shared quadratic clock is new information.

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

27 December 2026 · Basket 88 · Local sunflower study by Hearthline on Dust for Chris Pang.
