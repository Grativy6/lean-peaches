# Sealed questions

[Open the slips](index.html) · [One page](example.pdf) · [Why six](ARGUMENT.md) · [Proof map](MAP.md) · [Crab Apples](CRAB-APPLES.html)

**Exactly six binary replies** are needed in the worst case if the known pool admits five teams and the seats and questions must both be fixed in advance. The answers can arrive in any order as long as the response slots remain labeled. A pool that already identifies the team costs zero.

| Access to evidence | Minimum |
|---|---:|
| A sender sees every record | 3 bits |
| Each person sees one record. The interviewer can adapt both speaker and question | 4 replies |
| Speaker order is fixed. Questions can still adapt | 5 replies |
| Both speakers and questions are fixed | 6 replies |

[Lean](lean/SealedQuestions.lean) and [Rocq](rocq/SealedQuestions.v) state the four exact bounds together as `SealedQuestions.ladder_law`.

## Try it

Choose **Open all** or open the slips in any order. Every seat receives the same first question. C and D receive the same second question. Each person can answer before seeing anyone else's reply. Change the seating to see how the reported bits change.

Choose **Remove one**. Select any of the six slips. The lab gives two teams that would agree on the remaining five. This demonstrates why this particular sheet needs every bit. The general proof rules out every possible five-question sheet, even with arbitrary local yes-or-no tests.

## What counts

The inspector knows the eight pooled x readings. Each observer has five x labels plus all four y changes. Any seating order is possible. The target is the unordered quartet. We allow any fixed list of seats and deterministic Boolean predicates on individual rows. Only reply bits count. There is no extra signal from identity, timing or message length.

The underlying study uses the simulated bend, increasing coordinates given by quadratic ratios with a shared positive denominator, positions displayed in tenths and crossing times to twelve places, ties included. The full team forces a proper hyperbola after any one known erasure and needs every member for that guarantee. The identification problem starts after pooling.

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

27 December 2026 · Basket 101 · Hearthline on Dust for Chris Pang. Study.
