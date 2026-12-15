# Five readings and a moving clock · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[ForkBalance](ForkBalance.lean) · [StrictPressure](StrictPressure.lean) · [TwoArms](TwoArms.lean)

**Checks and data**　[controls.py](controls.py) · [endpoints.py](endpoints.py) · [independent.py](independent.py) · [saturation.py](saturation.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Verification

| Route | Evidence |
|---|---|
| [Balance](balance.md) | [StrictPressure](StrictPressure.lean) upgrades [the earlier decay proof](../../../total/WidthDecay.lean) to equality only for zero. [TwoArms](TwoArms.lean) proves recovery through the boundary and the weighted residual estimate. |
| [One ppm](ForkBalance.lean) | Direct mixture-level band guarantee from a cap of five components and actual linked times. Uses [PressureAllowance](../../../total/PressureAllowance.lean) and [PressureBand](../../../total/PressureBand.lean). |
| [Arbitrary distance](escape.md) | Hand construction by interpolation, contraction, a small-norm remote addition and a sign change. The final scalar implication on a continuous family is formalized by `fifth_on_path`. |
| [Five-width witness](example.md) | [Exact pairings and interval bounds](controls.py) on the whole parameter interval, plus [independent numerical solution](independent.py). The rounded starting coefficients are not the exact existence witness. |
| [Endpoint systems](endpoints.py) | Exact rank and right inverses for each single withdrawal at 99 rational times. The continuum result uses the forest argument. |
| [Arithmetic output](../../EVIDENCE.md) · [View tests](../../EVIDENCE.md) | Digests, reference values, margins and numerical control. Local browser test covers both themes, 32 masks and eight regular times, plus the exact threshold and controls. |

Input build and [consumer replay](../../replay.py) cover 35 modules. Lean 4.33.1 compiled with warnings as errors. Leanchecker and Lean4Lean each replayed the whole plan, and Lean4Lean counted 602 declarations with dependencies. The 17 new named results list only the three standard axioms. The hand proofs and interval software retain their separate roles.
