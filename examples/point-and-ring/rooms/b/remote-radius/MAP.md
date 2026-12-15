# Where could a faster ring first hide? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Boundary](Boundary.lean) · [Rival](Rival.lean)

**Checks and data**　[bounds.py](bounds.py) · [direct.py](direct.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

[Exclusion](distance.md) and [construction](witness.md) are hand proofs. The mathematical inputs include the spherical heat integral, density of allowed profiles and uniform approximation. [bounds.py](bounds.py) uses the [existing outward arithmetic](../outer/arith.py) for the interior cover and margins. [direct.py](direct.py) separately integrates in the angle and searches for both maxima numerically. [Results](../../EVIDENCE.md)

[Rival.lean](Rival.lean) checks projection, absolute comparisons, normalization and tilt. [Boundary.lean](Boundary.lean) checks moment inequalities, the possible rise of the nearby maximum and transfer of strict inequalities. The eight new named results are conditional. [The replay](../../EVIDENCE.md) includes the earlier [support module](../outer/Support.lean), Lean 4.33.1, both checkers and the standard three axioms.
