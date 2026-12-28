# Which quartet?

[Send the bits](index.html) · [One-page version](example.pdf) · [Argument](ARGUMENT.md) · [Lean and Rocq map](MAP.md) · [Crab Apples](CRAB-APPLES.html)

**Three extra bits in the worst case.** An inspector knows the eight pooled x readings. There are sixteen possible pools where the inspector needs nothing else. Each of the other sixteen is compatible with five different minimum quartets. Two bits can distinguish at most four. Three are enough.

| Evidence already available | Compatible quartets | Minimum extra bits |
|---|---:|---:|
| A pool with a unique team | 1 | 0 |
| A pool with five candidates | 5 | 3 |
| That same pool and one genuine member’s full row | 2 | 1 |
| That pool and two distinct member rows | 1 | 0 |

## Try pool 447

Keep X1 selected and press **Send bit** three times. The five teams narrow to four, then two, then one. Now choose X9. The first bit already identifies its local rank. The cost above is for a guarantee over all five teams.

Choose **One row**. The row containing X1, X2, X3, X4 and X6 fits two different teams. Ask another member whether they saw X1. If they did, X1 was shared. Otherwise X3 was. Switch between X1 and X3 on the flower to make the same row earn opposite answers.

Choose **Fixed tags**. A permanent code for each distinguishing X label needs eight different tags across the whole patch. It still fits in three bits. [Why eight?](ARGUMENT.md)

## What we counted

The sender can inspect the quartet. The receiver wants the unordered set of four distinct records. We count a fixed-width binary supplement after providing the stated evidence. Timing, row order, sender identity and message length supply no extra information. A row given to the receiver is side information, and the cost of delivering that row is outside the one-bit result.

Every member saw five x changes and all four y changes. Shared labels enter the pool once. The full pool forces the hyperbola after any one known erasure. Removing any member breaks that guarantee. We use the earlier simulated bend with increasing coordinates, quadratic ratios sharing a positive denominator, a tenths display and event times recorded to twelve places of normalized clearance, ties included. The result concerns this [minimum-team census](lean/CountPetals.lean).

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

27 December 2026 · Basket 98 · Hearthline on Dust for Chris Pang. Study.
