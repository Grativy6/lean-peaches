# Three readings, two rings, how many widths? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[TailBound](TailBound.lean) · [WidthCost](WidthCost.lean)

**Checks and data**　[ceiling.py](ceiling.py) · [direct.py](direct.py) · [earlier.py](earlier.py) · [floor_check.py](floor_check.py) · [limits.py](limits.py) · [premiums.dat](premiums.dat) · [reserve.py](reserve.py) · [tail.rs](tail.rs)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What was checked

| Claim | Evidence |
|---|---|
| [750,000 excluded](floor.md) | [Outward arithmetic](floor_check.py) and [20-panel results](../../EVIDENCE.md). Direct numerical integration on 81 additional points uses the unexpanded characteristic function. |
| [1,875,000 sufficient](ceiling.md) | [Earlier heat time](earlier.py) and clearances for 1,874,965 shared rates, 34 central widths and a reserved pulse. [Restoring the exact energy](../energy-cost/level.md) uses only the already available references and the pulse. |
| First upper estimates | [Coefficient-circle method](ceiling.py) and result, then [reserve a pulse](reserve.py) and three-width energy test. [Rust](tail.rs) and sampled recurrence for this looser count are numerical checks only. Its last squared tail samples underflow at times 21 and 23. Neither bound uses them. |
| [High-precision formula](spectrum.md) and [count](price.md) | [Tail brackets](limits.py) and six enclosures. [Direct NumPy quadrature](direct.py) and control values. The direct comparison initially lost digits subtracting almost equal whole integrals. Computing the omitted tail and factoring the optimizer difference separately resolved that discrepancy. |
| [Conditional Lean algebra](WidthCost.lean) and [coefficient transfer](TailBound.lean) | [Full replay](../../EVIDENCE.md) with Lean 4.33.1, warnings as errors, Leanchecker and Lean4Lean. Nine theorem reports use only standard axioms. Ten declarations include the ratio definition. [First six](../../replay.py). The analytic arguments, asymptotics and numerical enclosures are outside those formal proofs. |
| Local validation | [Checks and digests](../../EVIDENCE.md) of both modules and the code used for the saved margins. |
