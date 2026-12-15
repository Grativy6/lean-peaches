# Closest or cheapest? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Descent](Descent.lean)

**Checks and data**　[constants.py](constants.py) · [finite.py](finite.py) · [perturb.py](perturb.py) · [quadrature.py](quadrature.py) · [range_check.py](range_check.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Proof and controls

| Claim | Route |
|---|---|
| Finite improvement | [Rank and perturbation proof](edge.md). Two [rational controls](perturb.py) with [results](../../EVIDENCE.md). They test the correction independently of the general proof. |
| Location and existence | [Uniform bounds](uniform.md), [range calculation](range_check.py) and panels. [Derivative signs](finite.py) and one-ppm localization. [The closure argument](closure.md) treats attainment and exact boundary readings. |
| Conditional Lean results | [Descent.lean](Descent.lean) checks the quadratic adjustment, open energy endpoint, tangent direction, normalization and balance algebra under their hypotheses. [Replay](../../replay.py) covers all five names with Leanchecker and Lean4Lean at Lean 4.33.1. The analytic rank, compactness, approximation and asymptotic results are written proofs. |
| Limiting tradeoff | [Leading curve](frontier.md) and [second term](expansion.md). [Moment bounds](constants.py) with enclosures and [direct integration](quadrature.py) with [independent results](../../EVIDENCE.md). |
| Local curve | [Browser tests](../../EVIDENCE.md) across both themes and all settings. Separate 65-digit integration reproduces the rounded values at every setting. [Results and hashes](../../EVIDENCE.md). |

For the moment calculation put $r=\lambda/(2+\lambda)$. Sum the geometric expansion in $r(1-2u)$ through degree 100. The coefficients integrate by binomial expansion against the explicit moments. Integer square roots enclose the normalized moments on a $10^{-96}$ grid before cancellation. The absolute remainder for $c$ is at most $0.1r^{101}/((1-r)(1+\lambda/2))$. For $a$ use $0.1\cdot102 r^{101}/((1-r)^2(1+\lambda/2)^2)$. The two endpoint signs bracket the optimizer and the balanced choice. Only the marked constants have these interval checks. The rest of the plotted curve uses numerical integration.
