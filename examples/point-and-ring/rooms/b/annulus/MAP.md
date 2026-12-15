# A collector confined to a thin ring · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Contact](Contact.lean) · [Lifetime](Lifetime.lean)

**Checks and data**　[certificate.py](certificate.py) · [direct.py](direct.py) · [passive.py](passive.py) · [single.py](single.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Proof inventory

| File | What it checks |
|---|---|
| [Contact](Contact.lean) | Initial normalized energy, cancellation of disjoint forcing and the test, and the extracted-work inequality under the stated energy and weak equations. |
| [Lifetime](Lifetime.lean) | Square identity, using the time tail to cover the terminal norm, and the conditional ceiling and sensor-error inequalities. |
| [Ceiling derivation](ceiling.md) · [test profiles](certificate.py) | The PDE reduction and integrations by parts are by hand. Polynomial integrals are exact fractions. Exponentials and pi have rational bounds. The table of rational profiles suffices to verify the certificate without optimization software. |
| [Second integration](direct.py) | Independent direct square expansion using the same table, including the exterior inverse-square integral. Numerical checks of the time-tail identity at six horizons. |
| [Construction](attainable.md) · [lower checks](passive.py) | The positive load and the short-time limit use a heat comparison by hand. The lower work inequalities use rational integration bounds. |
| [Single reading](reading.md) · [box check](single.py) | Five witnesses from [the previous obstruction](../outer/upper.md), now with an absolute error radius independent of the work curve. |
| [Results](../../EVIDENCE.md) · [Lean replay](../../EVIDENCE.md) | Hashes and enclosure outputs, plus a two-module offline build with warnings as errors and both Leanchecker and Lean4Lean. |

Lean checks the abstract implication. The connection to the radial weak equation, the explicit test profiles, passive schedule and single-probe cover require the accompanying analysis and calculations. These models have no hardware validation.
