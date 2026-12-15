# A collector that changes the ring · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[BrakePulse](BrakePulse.lean) · [BrakeWork](BrakeWork.lean) · [EnergySplit](EnergySplit.lean) · [LoadedFlow](LoadedFlow.lean) · [MovedRing](MovedRing.lean) · [PaidSignal](PaidSignal.lean)

**Checks and data**　[check.py](check.py) · [frontier.py](frontier.py) · [physical.py](physical.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Proof and independent checks

| Module or receipt | Scope |
|---|---|
| [BrakePulse](BrakePulse.lean) | `amount_rate`, `terminal`, `passive`, `drag`, `realize` and `post` give the ramp, sign of the force and the allowed post-pulse family. |
| [LoadedFlow](LoadedFlow.lean) | `forced` supplies the Cartesian equations for this velocity, force and pressure at all nonnegative times. |
| [BrakeWork](BrakeWork.lean) | `draw_eq`, `kinetic`, `early_energy` and `enough` prove the force-work integral, the actual time-one bound and a sufficient stored charge. |
| [EnergySplit](EnergySplit.lean) | `actual_energy`, `balance` and `separate` give the energy derivative and signs of its two losses. `uniform_limit` and `uniform_ninety` give the algebraic ceiling from the uniform stored-charge inequality. |
| [MovedRing](MovedRing.lean) | `speed_rate`, `decreasing`, `crest_moved` give a strict, unique time-three maximum and a radius enclosure. |
| [PaidSignal](PaidSignal.lean) | `signals`, `paid_and_measured`, `gate` connect the reduced signal to the prior test. Each competing shape comparison requires the moment identities and interval bounds in [the outer proof](../outer/lower.md). |
| [Proof log](../../EVIDENCE.md) | Fifteen modules rebuilt with warnings as errors. Leanchecker and Lean4Lean replayed them, with 332 declarations in the latter pass. Source hashes, package versions and axiom reports are in the log. |
| [Numerical controls](physical.py) | Two resolutions of direct radial and temporal integration, pressure from the centrifugal integral, 24 finite-difference checks of the forced equations, and numerical direct maximization over a bounded radius interval. |
| [Intervals](check.py) and [tradeoff checker](frontier.py) | Rational checks on prices and the sharp limiting dose in this family. Reuse B's earlier [directed arithmetic](../outer/arith.py) and rerun both single-reading bounds. [Results and hashes](../../EVIDENCE.md) |

The general-dose and uniform-damping optimizations are by hand with rational enclosures. The link between the nonnegative loss formula and the radial strain integral is by hand and checked numerically. The finite pulse and its work bound are proved directly.
