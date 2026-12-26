# A point, its label, and the mass of a box

Imagine that I send you two dial readings and ask you to mark a point on a board. Then I ask you to write the name of its level beside it. Can the dials put you in exactly the right place and still give you the wrong name? In this chart you can make that happen with pencil arithmetic.

## Try the two dials

Use pairs of rational numbers. Multiply component by component. A star swaps the two components. A skew dial with setting \(a\) reads \((a,-a)\). Take the chart coordinate \(t=(2,3)\), the trace-one element \(\tau=(1,0)\), the skew coefficient \(k=(1,-1)\), and a fixed tail whose scalar reading is \(q=(1,0)\). The two dial settings \(b,a\) produce the point

\[
(x,y)=((b-1)/3+2a,\;-3a).
\]

Pick *any* target. You can reach it by taking \(a=-y/3\) and \(b=1+3x+2y\). Try \((4,-3)\). The dials are \(a=1,\ b=7\). Dial them back in and you recover \((4,-3)\). At \(a=b=0\), the point is \((-1/3,0)\). Its usual label \(k(b,-b)\) reads \((0,0)\). Its actual form value is \((0,-1)\). You can check that last reading directly. For \(s=(-1/3,0)\), add \(\bar s t=(0,-1)\), \(\bar t s=(-1,0)\), and \(q=(1,0)\). [Pencil controls in Lean](../../checks/SignedShiftWeights.lean)

The general correction to the usual label is \(\bar\tau(q-\bar q)\). It vanishes exactly when \(\bar q=q\). To see the difficult direction, call \(q-\bar q=d\). If \(\bar\tau d=0\), conjugation gives \(\tau d=0\) since \(\bar d=-d\). Adding gives \((\tau+\bar\tau)d=d=0\). This works even if \(\bar\tau\) cannot be cancelled. A Hermitian matrix supplies a self-adjoint value at every vector. A receiver interested in one vector can test its single \(q\). [Exact label test](../../CleanPeaches/ChartLabel.lean)

Change \(t\) to the nonunit \((1,0)\). Its conjugate has ring inverse zero under the chart convention. Every output now has second component zero. The target \((0,1)\) is unreachable. The choice of a unit earned something you can see on the board. The rational model tests the algebra. The measure statements below take their measures and normalizations as explicit inputs.

## What the box asks

The box asks whether *each* coordinate multiplied by \(u\) lies in the chosen integer ring \(O\). Write \(\kappa\) for the measure on a skew dial and \(\lambda\) for the ambient measure. The measured split identifies two independent skew readings with one ambient reading. At unit \(t\) one coordinate change scales by \(1/m(t)\), and the last scales by \(m(t)\). They cancel. Here \(m\) is the modulus specifying how multiplication transports the ambient measure. [Measure-preserving coordinate change](../../CleanPeaches/RegularChart.lean)

| What you ask for | What the inputs earn |
| --- | --- |
| The ambient point | Integration over both skew dials reproduces every measurable nonnegative reading of the ambient point. |
| The point and its form label | Carry the correction above. It costs zero exactly at a self-adjoint tail reading. |
| The box mass over **all** parameters \(\beta\), at fixed outer \(w\), fixed \(t,w'\) | If any fixed coordinate fails the scaled box test, the mass is zero. Otherwise only \(us\in O\) remains to test. At unit \(u\) with \(\lambda(O)=1\), its mass is \(1/m(u)\). |
| The box mass on **one** parameter \(b\), integrated over \(w\) | The signed row permits a family of shifts, so averaging gives an upper bound. The return coefficients price the tail’s content index at \(1/m(c)\). Enlarging the allowed family to all shifts is the inequality in the argument. |

The last line is where the original #11880 row does work. To reproduce the proof you need its integral coefficients, the returned column, a unit coordinate in the paired tail, both lattice normalizations, and the translation laws for the measures whose integrals you move. The formal statement also names its measurability and finiteness hypotheses. [Single-parameter bound and all-parameter mass](../../CleanPeaches/FixedQuadric.lean) · [Earlier volume calculation](SHIFT-VOLUME.md)

## What two participants can carry

Ask the reader for `chart.point`, `chart.label`, `chart.both`, `chart.marginal` or `quadric.bound`. The `--record` form supplies the original entry, its enclosing chapter and revision, the exact index digest, and the source-manifest digest covering that index. A program can trace the declaration to the Lean source. A person can change the worked example before accepting its interpretation.

Two participants can each name that manifest, declaration and task in an independently issued Book of PEACHES declaration. They can agree to replay the point calculation and disagree about the use of their notes. The optional checker compares an exchanged record with the actual indexed bytes and shows those individual terms. The checkout and reader work with an empty stamp list. [Book interchange and example](../../interop/README.md)

## Origin and open question

The two coordinates come from the readable community proof at m279. Its form observer reads both the point and its label. The box caller uses only the point. In our pinned comparison the portable coordinate proof replaces the complete inner bound. The surrounding chart-measure inequality still compiles at arbitrary middle matrices. Its original Hermitian statement follows as a specialization. For arbitrary matrices the measure is *defined* by the chart pushforward. Giving it the usual level-set interpretation requires the label test. The labelled integral was also replayed against its original statement. The CLEAN PEACHES release itself imports stock Mathlib and its locked dependencies. [Community form calculation](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/General/Measure/QuadricDisintegration.lean#L561-L600) · [Actual box caller](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L291-L357)

To replay the optional comparisons, build this portable checkout, then use a separate checkout of the linked community revision with its own dependencies built. From that community checkout, set `PEACHES` to the absolute path of the portable checkout and run the following commands in a clean worktree. Each patch names its original source file. The release build itself uses neither patch.

    git apply "$PEACHES/comparisons/m279/labelled-caller.patch" "$PEACHES/comparisons/m279/fixed-caller.patch"
    export PEACHES
    lake env sh -c 'export LEAN_PATH="$LEAN_PATH:$PEACHES/.lake/build/lib/lean"; exec lean -DwarningAsError=true "$1"' sh src/Lib/General/Measure/QuadricDisintegration.lean
    lake env sh -c 'export LEAN_PATH="$LEAN_PATH:$PEACHES/.lake/build/lib/lean"; exec lean -DwarningAsError=true "$1"' sh src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean

The [form-label comparison](../../comparisons/m279/labelled-caller.patch) retains the original labelled integral. The [box comparison](../../comparisons/m279/fixed-caller.patch) checks the stronger matrix statement and the original public statement side by side.

The next portable step must integrate over the remaining coordinates. Where can a nonunit be discarded as a set of measure zero, and what arithmetic bounds the accumulated content cost? Those are separate obligations on the route to Mathlib’s `RiemannHypothesis`.
