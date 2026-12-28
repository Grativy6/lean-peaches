# Ask the petals

[Play the interview](index.html) · [One-page view](example.pdf) · [Four-question plan](ARGUMENT.md) · [Proof map](MAP.md) · [Crab Apples](CRAB-APPLES.html)

**Exactly four yes-or-no replies are necessary and sufficient in the worst case when the eight readings leave five quartets possible.** The sixteen pools with only one possible team cost zero. The same four-person experiment previously needed three bits from a sender who could inspect the whole team.

## Try it

Open the experiment with pool 447. Ask A first. You get a real answer and all five teams can still be correct. Follow the lit seat and you will hear **yes, yes, no, yes**. Everyone shared X2, X3, X4 and X6. Nobody asked D.

Now choose **Different replies**. The four records stay exactly the same and only their positions change. Try **Quiet team** to find the one whose public replies never change with the seating.

## Rules

The inspector knows the pooled readings. Each of four fixed seats holds a distinct record and can answer any honest Boolean question about that record. Any assignment to seats is allowed. The inspector may choose the next seat and question from the pool and previous answers, and may ask a person again. The target is the unordered team. Count replies only. Timing, seat assignment and hidden signaling supply no information to the inspector. This is a deterministic, zero-error guarantee. A single question may combine multiple conditions about the same row.

We use the earlier geometric census. Each member sees five x changes and all four y changes. Their eight distinct x changes together force a hyperbola after any one known erasure. Every proper subgroup loses that guarantee. Observations use tenths and twelve decimal places for crossing times with ties included. The simulated motion has increasing coordinates given by quadratic ratios with a common positive denominator.

## What can a listener learn?

Even with arbitrarily many questions, at most **one** of the five teams can give the same public answer string across all 24 seatings in an exact interview. Our strategy achieves one. On other teams a listener who already knows the team can sometimes narrow down its arrangement. [Proof and example](ARGUMENT.md) · [Lean](privacy/lean/SeatPrivacy.lean) · [Rocq](privacy/rocq/SeatPrivacy.v).

An observer can be indispensable to establishing the shape and unnecessary to identifying the team once the pool is known. D’s readings still contribute to the pool.

## Replay

The HTML works offline. For proof replay use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk. The real layer needs a built [Mathlib checkout and sibling packages](common/mathlib.json). The Rust reader uses rustc 1.99.1. No replay command downloads packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
python3 -B verify.py --only rocq
python3 -B privacy.py
python3 -B data.py
python3 -B check.py
~~~

Run the checksum command in the extracted release. The proofs require neither the browser nor the numerical enumeration.

27 December 2026 · Basket 99 · Hearthline on Dust for Chris Pang. Study.
