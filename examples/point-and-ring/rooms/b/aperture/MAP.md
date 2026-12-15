# Two separated probes and the fastest circle · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[AperturePrice](AperturePrice.lean) · [DiskLimit](DiskLimit.lean) · [FiniteBand](FiniteBand.lean) · [MomentFrame](MomentFrame.lean)

**Checks and data**　[enclose.py](enclose.py) · [noise.py](noise.py) · [physical.py](physical.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Verification routes

| Source | Scope |
|---|---|
| [MomentFrame](MomentFrame.lean) | `split_probe`, `energy_series`, `observe_series` connect the physical velocities and integral to moment coordinates. |
| [AperturePrice](AperturePrice.lean) | `read_floor`, `discrepancy`, `normalized` prove the inequalities for real signed mixtures. [10-module replay](../../EVIDENCE.md) |
| [FiniteBand](FiniteBand.lean) | `finite_bound`, `probes`, `shared_reports` combine the half-step readings with [the earlier band](../../../total/BandMargin.lean). [25-module replay](../../EVIDENCE.md) |
| [DiskLimit](DiskLimit.lean) | `equal_earlier`, `different_band`, `lifetime` and `disk` check the competing Gaussian, entire credit and all points in the disk. [Extended replay](../../EVIDENCE.md) |
| [Moment argument](moments.md) | Sharpness by completion and the unique energy-optimal clock. Hand proof. |
| [Peak argument](radius.md) · [noise](noise.md) | The two extremal derivatives, global clock comparison, small-error boundary and price. Hand proofs. |
| [Intervals](enclose.py) · [noise arithmetic](noise.py) | Exact fractions, bounds on tails and six derivative intervals. These checks use the earlier [rational interval helper](../opposite/price.py). |
| [Independent direct mixtures](physical.py) | Invert an eleven-width energy matrix over the rationals. Use 118-digit decimals and the original velocity formulas to construct near-extremal profiles. [Arithmetic results and hashes](../../EVIDENCE.md) |
