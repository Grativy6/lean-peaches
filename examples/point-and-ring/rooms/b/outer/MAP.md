# One paid reading outside the small disk · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[OuterGate](OuterGate.lean) · [Support](Support.lean)

**Checks and data**　[arith.py](arith.py) · [lower.py](lower.py) · [physical.py](physical.py) · [upper.py](upper.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Verification

| Source | Scope |
|---|---|
| [Support](Support.lean) | `support` and `mandatory` prove the general real Hilbert space comparison. |
| [OuterGate](OuterGate.lean) | `physical`, `battery`, `reference`, `error_bound`, `shared_report` and `gate` check the charge and cutoff on the board's original functions. The gate takes a representation and the particular comparison inequalities as hypotheses. |
| [Driver](../../replay.py) · [proof log](../../EVIDENCE.md) | Fourteen modules, warnings as errors, pinned offline packages, Leanchecker and Lean4Lean, 351 declarations. Source hashes and axiom reports in the log. |
| [Lower proof](lower.md) · [checker](lower.py) | Hand reduction and rigorous arithmetic over the continuum of competing radii for the two instruments. Includes the infinite tail. |
| [Upper proof](upper.md) · [checker](upper.py) | Five limiting profiles, their strict exterior checks and a cover of the entire time and radius domain. Uses [directed rational bounds](arith.py) and the prior [Machin enclosure](../frame/tilt.py). |
| [Physical control](physical.py) · [output and hashes](../../EVIDENCE.md) | Independent direct velocity calculations for finite Gaussian realizations, the [physical-time charge integral](../../shared/physical_check.py), and budget arithmetic. The direct evaluations use numerical approximations. |

The Lean proofs do not incorporate the Python interval certificates. The two need to be read with the hand arguments to obtain the full guarantees.
