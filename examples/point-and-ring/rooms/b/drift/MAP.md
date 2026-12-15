# Buy the reference now or wait? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[BankBounds](BankBounds.lean) · [DriftBank](DriftBank.lean) · [EarlyPurchase](EarlyPurchase.lean) · [History](History.lean) · [OneReading](OneReading.lean) · [SameInstant](SameInstant.lean)

**Checks and data**　[certificate.py](certificate.py) · [control.py](control.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Verification routes

| Source | Scope |
|---|---|
| [History](History.lean) | `endpoint`, `zero_interval`, `winner` characterize endpoint feasibility and the worst all-zero report for finite histories. |
| [DriftBank](DriftBank.lean) | `slice`, `leftover` prove the discounted purchase law and comparison to the lossless battery at the level of the actual stored work. |
| [OneReading](OneReading.lean) | `reduce` keeps just one purchase on the worst branch. `original_gap` uses the earlier [actual-power example](../timing/BoardWindows.lean). |
| [BankBounds](BankBounds.lean) | `bounds` and `bracket` give uniform polynomial bounds up to time ¾ at physical loss 1.25. |
| [EarlyPurchase](EarlyPurchase.lean) · [SameInstant](SameInstant.lean) | `change_of_answer` checks the early purchase, failure of the old dial and impossibility of every simultaneous split. |
| [Driver](../../replay.py) · [replay](../../EVIDENCE.md) | 35 modules with warnings as errors, checked by Leanchecker and Lean4Lean. The latter checked 668 declarations. The log includes source hashes, pinned chapter, dependencies and axiom reports. |
| [Rational cutoff](certificate.py) | Exact power-series integration with a positive tail bound, drift interval, derivative signs and the upper tangent estimate. Uses the [directed arithmetic helper](../outer/arith.py). The global optimization argument is by hand. |
| [Independent checks](control.py) · [results](../../EVIDENCE.md) | 1,331 integer histories and two report pairs with identical error bars, plus [physical-time quadrature](../../shared/physical_check.py) with eight and sixteen panels. |
