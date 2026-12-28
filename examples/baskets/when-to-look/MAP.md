# When to look · Proof and replay

[Result](README.md) · [Argument](ARGUMENT.md) · [One page](example.pdf) · [Explorer](index.html)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked whether choosing the five observation times can force a hyperbola with eleven decimal places. This basket builds on the ordered-ring proof of The twelfth place, preserving its physical units and the two-pivot trajectory. It adapts the interval directions, measurement schedule, calibration and controls in separate modules. The original study remains unchanged.

## Proof route

| Layer | Lean | Rocq | Main results |
| --- | --- | --- | --- |
| Interval geometry | [TimedGuard](lean/TimedGuard.lean) | [TimedGuard](rocq/TimedGuard.v) | ray_law evaluates the new diagonal. signs_law, guard_law and uniqueness_law cover both envelopes, the five incidences, the rank minor, the determinant, the type and proportionality. |
| Measurements | [TimedReports](lean/TimedReports.lean) | [TimedReports](rocq/TimedReports.v) | eleven_law and schedule_law certify the chosen ticks and eleven-place centers. reference_law checks the finer envelope. rivals_law and coarse_law cover zero through ten. one_step_law checks the tick-445 failure. |
| The existence theorem | [Timing](lean/Timing.lean) | [Timing](rocq/Timing.v) | eleven_boxes_law identifies the measured boxes. eleven_fit_law proves the universal result for 125, 444 and 828. schedule_exists_law quantifies the choice of three ordered interior ticks with endpoints fixed. sharp_law combines the coarser witnesses with both guarantees. |
| Standard real coordinates | Ordered ring abstraction | [RealTiming](rocq/RealTiming.v) | eleven_real and eleven_unique specialize the eleven-place results. The other three results cover the threshold, refinement and uniqueness at finer scales. |

[Proof output](results/Verification.txt) · [Verifier](verify.py) · [Paired inventory](common/Timing.terms). The verifier checks 36 corresponding theorem names and compares [33 geometry definitions](common/TimedGuard.terms) and [26 measurement definitions](common/TimedReports.terms) by their text and signatures. Humans still have to inspect the remaining interfaces and the translation from the intended question.

The core uses ordered-ring laws. At eleven places the unknown point coordinates are expressed in half-units of the last decimal, with scale 2 × 10¹¹. At twelve places and beyond the reference scale is 10¹². Multiplying both axes by a positive constant preserves the conic type. The free points are not restricted to rational numbers.

## Checks and assumptions

- The Lean default kernel and lean4lean replayed one export of all 36 named results. The Lean axiom reports use subsets of propext, Classical.choice and Quot.sound.
- All 38 Rocq core proofs, including helpers, are closed under the global context. The abstract arithmetic and order requirements are explicit theorem parameters. rocqchk checked the dependency closure.
- The separate Rocq standard real-number instantiation reports ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. Its five results are audited separately and rocqchk checked the compiled module.
- Eight edits per system are required to fail in the intended proof. The verifier first checks the intact isolated proof. The controls include a shifted time, a modified equation, swapping rival coordinates and requiring the coarser alternatives to agree at eleven.
- [Early in Lean](examples/Early.lean) · [Early in Rocq](examples/Early.v) · [Supplement verifier](early.py) · [Log](results/Early.txt). These two additional closed arithmetic checks use the exact earlier fraction 44399999999999/100000000000000. They test nearest rounding, strict inclusion, incidence, rank and conic type for the two compatible reconstructions.

## Independent computations

- [Search and data](data.py) · [Schedule table](examples/scan.json) · [Log](results/Agreement.txt). Exact fractions regenerate the candidate times, the class of the original arc, both calibration tables, the neighboring report and both sets of alternatives. The 64-element shortlist is a heuristic. The 702-element search is exhaustive only along the stated one-dimensional slice.
- [Python reader](check.py) · [Rust reader](reader/corners.rs) · [Log](results/Execution.txt). Python combines pairs of lines. Rust uses the first three points as an affine basis. Two builds agreed on all 718,848 corner labels for the slice, plus controls. The integral signs come from exact arithmetic. The count of corner tests never substitutes for the interval proof.
- [Offline controls](results/Browser.txt). The explorer recomputes reports and corner labels with integer products. It distinguishes paired proof, additional executable interval passes, corner-only passes and counterexamples. The enlarged bow is a display of perpendicular distance from the chord against clearance fraction. It is not the physical arc at equal scales.

## Replay

Open [index.html](index.html) offline. From the unzipped directory on Linux use Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk, Rust 1.99.1 and Cargo. Only check.py needs the packages pinned by [Cargo.lock](reader/Cargo.lock) in Cargo’s cache, including num-bigint 0.4.8.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate --real
python3 -B early.py
python3 -B data.py
python3 -B check.py
~~~

Omit --real to replay only the generic proof. The original and altered schedules are fixed in advance. No external data source or web service is needed for the explorer.

## Unresolved

[How much variation in the observation times could another schedule tolerate?](NEXT.md)
