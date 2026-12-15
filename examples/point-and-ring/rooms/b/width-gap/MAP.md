# How many Gaussian widths can hide a faster ring? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Width](Width.lean)

**Checks and data**　[bounds.py](bounds.py) · [direct.py](direct.py) · [moments.py](moments.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

| Route | What is established |
|---|---|
| [Contour](contour.md) | Orthonormal exponential basis, evaluation by residues, finite uniform bound and asymptotic upper estimate. |
| [Width guarantee](README.md) | The same pressure allowance split across disjoint regions of squared radius. |
| [Counterexample](witness.md) | Limiting shape, finite-difference approximation and actual Gaussian prescription at sufficiently large scales. |
| [Leading terms](limits.md) | Proof by moments, with separate optimizations for least count and nearest exterior maximum. |
| [Width.lean](Width.lean) | Six conditional algebra and norm checks. These include the rational factor, maximal ray bound, addition of the three estimates, split budget and numerical room for the competitor. |
| [bounds.py](bounds.py) | Outward and integer bounds for the constants in the paper proof. |
| [direct.py](direct.py) | Numerical quadrature versus residues for five rates. Independent factorial calculation and adjacent polynomial formula for the large example. |
| [moments.py](moments.py) | Exact checks of 25 returning path counts and finite traces through order six, plus numerical examples. |
| [Calculation log](../../EVIDENCE.md) · [Lean log](../../EVIDENCE.md) | Outputs and hashes, standard axiom list, Leanchecker and Lean4Lean replay. |

The contour integration, physical reduction, realization of the competing family and limit arguments are by hand. The checks do not constitute an end-to-end formalization. Neither example imposes a common bound on initial energy or cancellation in the coefficients.
