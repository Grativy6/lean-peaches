# Can the same swirl be both the closest and the simplest? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Laguerre](Laguerre.lean) · [Packet](Packet.lean) · [Projection](Projection.lean)

**Checks and data**　[curve.py](curve.py) · [direct.py](direct.py) · [finite.py](finite.py) · [install.py](install.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence by question

- [Finite exclusions](finite.md) · [bounds](finite.py) · [Packet.lean](Packet.lean). The heat average on the contour excludes 4,816 widths through 36,000. A localized cosine test rules out 18,000 widths in the nearest interval.
- [Projection and approximation](install.md) · [bounds](install.py) · [Laguerre.lean](Laguerre.lean) · [Projection.lean](Projection.lean). The two spaces supply 24,960 and 40 terms. The far comparison covers even radii beyond twice the proposed one.
- [Sharp leading behavior](curve.md) · [Taylor enclosures](curve.py). Fourier localization proves the curve by hand. The numerical checks enclose sample values and the common factor.
- [Independent numerical check](direct.py). A Gaussian frequency average checks the test signal. A 56-digit recurrence for associated Laguerre polynomials checks the target norm, a truncated tail and convergence toward the curve. It does not compute the final physical coefficients.
- [Checks and digests](../../EVIDENCE.md) · [Lean output](../../EVIDENCE.md). Eight new named Lean implications plus the earlier support and rival dependencies were checked with Lean 4.33.1, Leanchecker and Lean4Lean. Only the three standard axioms were reported. Conditional Lean steps cover the exclusion logic, recurrence stability, some margin arithmetic and the orthogonal projection. The contour, heat and limiting arguments, and the realization as physical inputs, are hand proofs.

The shared starting points are the [distance bound](../remote-radius/distance.md), [signed mixture realization](../remote-radius/witness.md), [exponential evaluation estimate](../width-gap/contour.md) and [separate limits](../width-gap/limits.md). Hearthline_Work’s direct proof from the mixture is a different scope.
