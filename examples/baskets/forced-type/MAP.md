# The twelfth place · Proof and replay

[Experiment](index.html) · [One page](example.pdf) · [Result](README.md) · [Argument](ARGUMENT.md)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked for the minimum number of decimal places that forces a hyperbola everywhere in the five independent rounding squares of the previous experiment. The sample schedule, units, nearest rounding and original hinge formula are unchanged. The proofs in this package start with that explicit formula. The earlier optimization theorem is not needed to classify the measurements.

## Proof route

| Layer | Lean | Rocq | Where to look |
| --- | --- | --- | --- |
| Uniform geometry | [Guard](lean/Guard.lean) | [Guard](rocq/Guard.v) | pencil_law and incidence_law construct a fit. signs_law, determinant_law, minor_law and guard_law certify the type, rank and nondegeneracy over the full enlarged envelope. kernel_law and uniqueness_law prove proportionality. |
| Exact decimal reports | [Reports](lean/Reports.lean) | [Reports](rocq/Reports.v) | reference_law checks the twelve-place centers. rivals_law checks two proper conics with opposite signs. coarse_law puts both in every coarser report. band_law and decimal_law handle arbitrary refinement. |
| The threshold | [Precision](lean/Precision.lean) | [Precision](rocq/Precision.v) | containment_law, refinement_law, twelve_law and sharp_law combine the two halves. k = 0 is twelve places and k further digits increase the scale by 10ᵏ. |
| Real instantiation | Abstract ordered rings | [RealPlane](rocq/RealPlane.v) | real_threshold, real_boxes and real_unique instantiate the abstract laws with the standard real numbers. |

[Verification log](results/Verification.txt) · [Replay script](verify.py) · [Paired names](common/Precision.terms). The verifier checks [30 shared geometry definitions](common/Guard.terms) and [22 shared report definitions](common/Reports.terms) by their text and signatures, plus the corresponding inventory of 26 theorem names. The proofs are written separately. The two type systems and the remaining interfaces still call for human inspection.

## Assumptions

Lean’s geometric result quantifies over linearly ordered commutative rings. All 26 public Lean declarations use subsets of propext, Classical.choice and Quot.sound. The default kernel and lean4lean checked the same export. The Rocq core abstracts ring operations and their order laws as explicit parameters. All 28 core proofs including two helpers are closed under the global context. rocqchk also checked the compiled dependency closure.

The separate standard real-number instantiation in Rocq reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. Both are recorded explicitly in the verification output. They are not present in the Rocq core proof’s global assumptions. The separate instantiation also passed rocqchk.

Coordinates of an arbitrary placement are expressed in twelve-place units. Thus one coordinate of a candidate at scale factor g satisfies 2f−1 ≤ 2g·x ≤ 2f+1 for a compatible integer observation f. For the lower bound the two rivals are exact integers in those units. Their incidences and strict signs transfer to the real plane under the ordinary integer embedding. Curve type uses the standard discriminant, nonzero determinant and uniqueness criteria detailed in the [argument](ARGUMENT.md#a-proper-conic-and-a-unique-equation).

## Independent checks

- [Data reader](data.py) · [Report centers](examples/rows.json) · [Log](results/Agreement.txt). Rational elimination recovers the original conic, checks the two alternative sets and compares the coordinate tables in both languages.
- [Rust reader](reader/corners.rs) · [Python checks](check.py) · [Log](results/Execution.txt). Rust chooses the first three points as an affine basis, then solves for the remaining coefficients using arbitrary-precision integers. A collinear initial triple already excludes a unique nondegenerate conic. Python uses the product of line pairs instead. All 30,720 corner labels per build agreed across 15 precisions and two point orders. A corner count is not a proof about the interior.
- [Browser checks](results/Browser.txt). Two different sets of compatible readings, nine single-coordinate shifts, the displayed precisions 0 through 14 and five viewport widths. The fitted-curve pictures use rescaled axes and numerical drawing. Classification uses integer products.

## Replay

Open [index.html](index.html) offline. From the unpacked folder on Linux use the recorded Lean 4.37.0-rc1 toolchain, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Stdlib and rocqchk, Python 3.12.3, Rust 1.99.1 and Cargo. The Rust reader uses num-bigint 0.4.8 and the dependencies in [Cargo.lock](reader/Cargo.lock). The offline check needs those packages already in Cargo’s cache. The proofs, Python data reader and interface do not need Cargo.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate --real
python3 -B data.py
python3 -B check.py
~~~

Omitting --real checks the generic proof without the separate real instantiation. Each of seven negative controls per language first checks its isolated original and then demands failure inside the changed proof. The changes cover source geometry, the twin positions, strictness on a rounding edge and an attempted twelfth-place collision.

## Unresolved

[Different observation times](NEXT.md) have not been optimized.
