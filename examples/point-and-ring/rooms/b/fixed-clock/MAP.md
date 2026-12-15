# Same numbers, different ring · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Delayed](Delayed.lean) · [DelayedPeak](DelayedPeak.lean) · [Opposite](Opposite.lean)

**Checks and data**　[bounds.py](bounds.py) · [direct.py](direct.py) · [laguerre.py](laguerre.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Proof and checks

| Route | Support |
|---|---|
| [Exact calculation](threshold.md) | [Delayed](Delayed.lean) proves the squared-turn bound for nonzero delay and the recovery identity for realizable starting widths. [DelayedPeak](DelayedPeak.lean) gives the stationary comparison and uniqueness. [Opposite](Opposite.lean) verifies both attainable readings, the opposite conclusions at 0 and 1, and the rounded pressure error bound. |
| [General classification](classification.md) | Hand proof for arbitrary times and exact readings. Uses the [remote mixture](../withdrawals/graph.md). Physical controls also check the growing turn-to-pressure ratio for a turn beginning before the pressure. |
| [One-ppm exclusion](rounded.md) | Hand estimates with [outward calculations](bounds.py) and signs and margins. The clock-variable monotonicity proof is in the threshold note. |
| [Opposite witnesses at the same true values](escape.md) | [Integer enclosure](laguerre.py) and [output](../../EVIDENCE.md) at 223,120 terms. [Separate decimal recurrence](direct.py) sums the squares directly. The existence argument does not produce a numerically stable list of the large mixture’s coefficients. |
| [Local example](try.html) | Browser settings at 320 and 760 pixels gave matching records. [Independent radius checks](../../replay.py) verify a derivative sign on both sides of every displayed rounding interval. All 1,313 values, timestamps, widths and source hashes. |

The 27 inputs and three consumers ran at Lean 4.33.1 with warnings as errors. Leanchecker and Lean4Lean replayed all 30 modules. Lean4Lean counted 557 declarations including dependencies. The 27 new named results report only standard axioms. The general classification, clock threshold and one-ppm width estimates have their own hand proofs and computational checks.
