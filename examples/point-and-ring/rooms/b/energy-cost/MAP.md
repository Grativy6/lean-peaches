# The last hundredth of initial energy · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[EnergyPrice](EnergyPrice.lean)

**Checks and data**　[independent.py](independent.py) · [joint.py](joint.py) · [level.py](level.py) · [outside.py](outside.py) · [panels.dat](panels.dat)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What carries the calculation

| Result | Evidence |
|---|---|
| [Kernel moments](heat.md) | Hand proof from Gaussian products, a single angular variable and three moments. Audit checks arithmetic constants, tails, saved comparisons and display cutoffs. |
| [Initial energy exclusion](lower.md) | [Rational and interval calculations](joint.py) cover 19 closed panels. The initial [panel run](../../EVIDENCE.md) used the narrower energy for the outer radius check. The final version verifies that exclusion up to 23,764 as well. |
| [Outside construction](upper.md) | [32 rational center inputs and the remote profile](outside.py) and enclosures. The construction first uses spherical heat averages, then approximates by finite Gaussian mixtures. The precise number of terms is unspecified. |
| [Matching initial energy](level.md) | Written small-width limit, [explicit three-width family](level.py) and bracket. |
| [Conditional algebra](EnergyPrice.lean) | [Replay](../../replay.py) in Lean 4.33.1 with warnings as errors. Leanchecker and Lean4Lean each replayed the module. Seven named results, 14 declarations with generated auxiliaries. The new kernel estimates, physical approximation and numerical bounds are separate from the Lean claims. |
| [Independent comparison](independent.py) | Direct numerical integration at 76 decimal digits with two step sizes, using the unexpanded moment factors. It is a numerical check, with exponentially small tails omitted. The interval proof uses no quadrature. |
| [Energy control](try.html) | [Browser check](../../EVIDENCE.md) and [results](../../EVIDENCE.md) on mobile light and desktop dark. The final comparison matches all 1,501 settings and records source hashes. |
