# Break the clock loop · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Directed](Directed.lean) · [Intervals](Intervals.lean) · [ThreeRecords](ThreeRecords.lean)

**Checks and data**　[check.py](check.py) · [clock.py](clock.py) · [reader.py](reader.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

| File | What it establishes |
|---|---|
| [Directed.lean](Directed.lean) | A path back through tight pressure and turn links recovers the reference from the actual mixture assumptions. Checks the three-slip recovery and the additive allowance bound. |
| [ThreeRecords.lean](ThreeRecords.lean) | Verifies the exact reference numbers, alternative pressure and turn values and the strict exterior advantage for each single deletion. |
| [Intervals.lean](Intervals.lean) | Consecutive pressure links, a closing turn, affine clock arithmetic and an exact characterization of answer equivalence by inclusion-minimal sets. |
| [check.py](check.py) · [clock.py](clock.py) | Exact rational measurements, outward speed comparisons, interval enumeration, independent graph relaxation and interpolation checks. [Output](../../EVIDENCE.md) |
| [reader.py](reader.py) | Offline Rust labels and round trips for the four-link case. The input is regenerated in a temporary folder. [Rust output](../../EVIDENCE.md) |
| [Browser check](../../EVIDENCE.md) | All eight withdrawal states under light mobile and dark desktop layouts. Checks retained inequalities and the plotted maximum. [Results](../../EVIDENCE.md) |
| [Combined replay](../../replay.py) | Uses the pinned [local installation](../../replay.py) and a private temporary build directory. Prerequisites · [Replay](../../replay.py) |

Both Leanchecker and Lean4Lean replayed 30 modules with the local Lean 4.33.1 installation. All source hashes and replay entries were verified. The 25 new named results use at most the three standard axioms. The converse for arbitrary logs, timing classification at fixed raw readings and Catalan enumeration are hand arguments. Finite checks are described separately. Nothing was added to the underlying Lean or Rust packages.
