# Five corners · Proof and replay

[Question](README.md) · [Try it](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked for the least turn that retains maximum common clearance on any seven of the same 62 simulated sunflower gaps. This local basket keeps the existing observations and the free shared corner. The earlier studies remain unchanged.

## Exact paired result

[Lean](lean/FiveCorners.lean) · [Rocq](rocq/FiveCorners.v) · [Shared expressions](common/FiveCorners.terms) · [Primitive names](common/Vocabulary.txt) · [Verification](results/Verification.txt)

| Claim | Meaning |
| --- | --- |
| ExactWidthLaw | Full clearance forces the usable side to equal 899/1396. |
| AssignmentLaw | Retain the inset contacts while assigning four cells to one arm and three to the other, in either order. |
| ScreenLaw, NamesLaw | Three graph deletions force the names of a competitive trio. |
| SpanPairLaw | Ordered displacements between rows 56 and 61 bound the second slope. Equality forces opposite corners. |
| AngleLaw | The dot product is positive and 232137350 times the absolute determinant is at most 419471661 times that product. |
| RigidityLaw | Equality fixes the common corner and both supporting directions up to exchanging arms. |
| LiftLaw, ContactLaw, RatioLaw | Deliver the seven contacts in binary integers, connect the scales to the original model and check the angle exactly. |
| AttainedLaw, BudgetLaw | One connected seam attains the bound. Any positive-denominator lower demand on the opening tangent is possible exactly up to that bound. |
| RefundLaw | The new tangent lies strictly between that of the earlier full-margin example and the zero-margin optimum. |

The comparison includes 31 shared definitions and statements, 13 new public Lean results and 91 from six pinned modules. Both Lean readers replay one export. The Rocq inventory includes 26 new proofs, including helpers. Each language also rejects eight alterations of the graph, the geometry or the angle. The verifier first checks the isolated control with the original inputs.

The proof reuses the [field certificate](lean/pinned/BentTrial.lean), [coarse bounds](lean/pinned/GentleTurn.lean), [inset model](lean/pinned/Clearance.lean) and [first-arm equality](lean/pinned/ThreeCorners.lean). Some private Lean counting and interval helpers are restated in the current namespace. Rocq imports the previous helpers directly. Shared expressions provide an inspection surface. The meaning of the two sets of primitives still needs human review.

## Finite and visual checks

- [Raw observations](examples/70-32.csv) · [Exact seam](examples/five.json) · [Prior angle](examples/corners.json) · [Prior margin](examples/clearance.json)
- [Python slope sweep](crosscheck.py) · [Agreement log](results/Agreement.txt). Compare all 62 rows with both prover inputs. Inspect every remaining trio at both widths and evaluate the graph on the narrow slope interval.
- [Rust projection search](aperture.rs) · [Exact clipping](check.py) · [Execution log](results/Execution.txt). Both builds recover the unique quartet and the best nonnegative second slope under the prior ceiling. Check all three paths, their 21 contacts and 1,001 intermediate margin settings. The general lower bound also needs the geometry of a common joint.
- [Browser checks](results/Browser.txt). The illustration uses exact integer tests for the supporting lines and numerical drawing coordinates. Both controls were tested across their full slider ranges. The real-valued interpretation and the [intermediate-width argument](ARGUMENT.md#between-the-endpoints) are written separately from the paired proof.

## Replay

Open [index.html](index.html) offline. For the proofs, use the unpacked folder on Linux. The recorded environment used Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with rocqchk.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
python3 -B check.py
~~~

[Verifier](verify.py) · [Lean toolchain](lean/lean-toolchain). The scripts use local proof sources and temporary builds. The Rust reader accepts exactly 62 distinct integer coordinate pairs within ±10,000 in a 2,048-byte input. It tests two fixed widths and assumes the earlier nonnegative slope ceiling of 439/395.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true aperture.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./aperture
~~~

## Unresolved

[How would two joints change the problem?](NEXT.md)
