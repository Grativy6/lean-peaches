# How eight probes can beat nine · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Diameter](Diameter.lean) · [EightFree](EightFree.lean) · [EightPaid](EightPaid.lean) · [Unpaired](Unpaired.lean)

**Checks and data**　[controls.py](controls.py) · [free_price.py](free_price.py) · [price.py](price.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What was checked

| Source | Scope |
|---|---|
| [Unpaired](Unpaired.lean) | Equilateral fifth-wave counterexample, the mask on any three distinct new lines, and the spectrum of its correction term. |
| [Diameter](Diameter.lean) | Opposite cancellation and the exact scalar at any new bearing, using [Geometry](../frame/Geometry.lean). |
| [EightPaid](EightPaid.lean) | The 263.99 split, residual bound and a strictly correct sign through arbitrary half-turn-odd disturbances. [Eight-module replay](../../EVIDENCE.md) |
| [EightFree](EightFree.lean) | The regular eight positions in turns and radians, a 60.019 bill, [A's actual coverage](../../a/Coverage.lean) under every common rotation, and the sign using the same eight gauges. [Nine-module replay](../../EVIDENCE.md) |
| [Fixed prices](price.py) · [free prices](free_price.py) | Rational interval checks for the analytic reductions. They reuse the [Machin enclosure](../frame/tilt.py). The all-layout proofs, including the determinant inequality and the coverage split, are by hand. |
| [Independent numerical controls](controls.py) · [results](../../EVIDENCE.md) | Direct wave evaluation and adverse reports, eight equality examples, 48 irregular arrays for orders 1 through 8 and the hashes of the Python inputs. |

Both local builds used Lean 4.33.1, the existing Point and Ring manifest and pinned packages. Leanchecker and Lean4Lean replayed the named modules with shared imports. Their declaration counts overlap. Logs include the source hashes and axiom reports. The Corpus and shared build dependencies were read in place.

Run in this folder in the prepared Linux environment. Temporary compiler outputs are isolated and removed by the drivers.
