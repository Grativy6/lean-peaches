# The bend’s trace · Verification

[Result](README.md) · [Interactive geometry](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked which shape the bend traces as both arms rotate about their fixed pivots. This local basket keeps the same 62 gaps, clearance interval and freely placed bend. The field is simulated.

## Main proof

[Replay log](results/Verification.txt) · [Verifier](verify.py). The three new modules share 51 definition and statement bodies, including 26 named laws. The scripts compare common bodies, declared types and primitive vocabulary headers. Primitive meanings still require human review.

| Claim | Lean | Rocq | Common definitions |
| --- | --- | --- | --- |
| Every optimum meets both pivot lines. The finite construction reaches their intersection. | [OptimalJoint](lean/OptimalJoint.lean) | [OptimalJoint](rocq/OptimalJoint.v) | [Terms](common/OptimalJoint.terms) · [Names](common/OptimalJoint.vocab) |
| A point is reached exactly when it lies on the hyperbola with a positive recovery denominator and an admitted width. | [Hyperbola](lean/Hyperbola.lean) | [Hyperbola](rocq/Hyperbola.v) | [Terms](common/Hyperbola.terms) · [Names](common/Hyperbola.vocab) |
| The chord, uniform and witness bounds, height comparison and three-position determinant are exact. | [BendTrace](lean/BendTrace.lean) | [BendTrace](rocq/BendTrace.v) | [Terms](common/BendTrace.terms) · [Names](common/BendTrace.vocab) |

Start with ForcedLaw, MeetingLaw and TraceLaw in OptimalJoint. In Hyperbola, read NormalLaw for the shape, ArcLaw for both directions, and InverseLaw and SingleLaw for recovery. In BendTrace read NoThreeLaw, DepthLaw, MiddleLaw, LaterLaw and CompareLaw.

Eleven pinned modules retain the prior [field](lean/pinned/BentTrial.lean), [width result](lean/pinned/Clearance.lean), [optimal displacements](lean/pinned/PivotBound.lean), [finite construction](lean/pinned/MovingJoint.lean) and [all-margin theorem](lean/pinned/TwoMidpoints.lean). The main proof replays 156 public Lean results including the previous 130. The two Lean readers use the same export. Rocq checks 35 new claims and helpers and rocqchk reads the compiled dependency closure. Ten alterations per language are required to fail at the intended proof after its isolated original passes.

## Rounding supplement

[Lean](examples/Rounded.lean) · [Rocq](examples/Rounded.v) · [Reconstruction and replay](rounding.py) · [Log](results/Rounding.txt). Four closed checks per language cover digits 4, 6, 8 and 9, with five samples at quarter steps of the clearance range. The two languages each check strict nearest rounding, incidence, a nonzero minor, nondegeneracy and the discriminant sign. The script independently regenerates both sets of input literals, audits the declarations, replays an export with both Lean readers and checks the Rocq module. These four extra claims are separate from the main counts.

## Independent checks

- [Original observations](examples/70-32.csv) · [Exact fit](crosscheck.py) · [Log](results/Agreement.txt). The input permutation matches both earlier prover tables. Exact row reduction checks three sets of five points, reversed ordering, a duplicate and an incompatible sixth point.
- [Rust construction](arms.rs) · [Python reader](check.py) · [Log](results/Execution.txt). Two Rust builds compute each joint by intersecting the lines through four extremal contacts. Python checks the inverse, branch, hit groups, width and chord distance at 1,001 settings, the [two](examples/corners.json) [endpoints](examples/five.json), and the later peak. The Rust reader expects exactly the 62 reported coordinate pairs in their original order. Input and arithmetic bounds are enforced.
- [Browser log](results/Browser.txt). The explorer uses numerical drawing coordinates, a magnified height plot, and separately normalized principal axes for the example fits. It uses the recorded conic coefficients and signs. The browser is outside the proof boundary.

## Continuous interpretation

The paired statements use scaled integers. For a real width below 1, contacts in smaller squares can be approximated inside slightly larger rational squares by approximating the endpoints and the contact parameters. Strict improvements and strict separation from the earlier 9/5 test would survive such approximation. At width 1 the inherited unit-square count argument needs only that a real line intersecting rational boxes can be replaced for counting by one with rational parameters. At fixed normal signs, normalize its sum of absolute components to 1. Projected-interval comparisons then have rational coefficients in one parameter. A nonempty interval has a rational choice and so does its allowed level. The same-side and angle inequalities use the actual directions. The ensuing equality cases and explicit intersection equations in the [argument](ARGUMENT.md) are valid over real coordinates. No replacement of a real direction by a rational one is used to assert equality of angles.

## Replay

Open [index.html](index.html) offline. From the extracted ZIP on Linux run the following commands. Recorded versions were Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with rocqchk.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
python3 -B check.py
python3 -B rounding.py
~~~

The following command shows the slider index, the joint’s x numerator, y numerator and their common denominator.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true arms.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./arms
~~~

## Unresolved

[The precision needed for robust identification](NEXT.md) remains open.
