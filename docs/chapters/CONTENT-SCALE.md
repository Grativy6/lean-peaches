# Where one power of scale goes

Put a box in three coordinates. Suppose pulling a set back through the chosen unit multiplication doubles its measure. An ordinary three-coordinate box gets a factor of \(2^3=8\). Now put a weight on every vector. Its weight is the measure of all the scalars that take its selected entries into the integer ring. Measuring that weighted box gives a factor of **four**. The missing two was already in the weight.

Here is the calculation with the direction visible. Write \(W(v)\) for the content weight, \(P_u x=ux\) coordinatewise, and \(d\) for the one-coordinate pushforward factor. A multiplier \(a\) passes for \(uv\) precisely when \(ua\) passes for \(v\). Thus \(W(uv)=dW(v)\). This step also covers the convention that a chosen nonunit entry gives infinite indexed content. Unit multiplication preserves which entries are units. [The multiplier set and the scaling rule](../../CleanPeaches/ContentScale.lean)

Let \(B_u\) consist of the \(x\) for which every \(u x_j\) is integral. Write \(C(u)\) for the integral of \(W\) over \(B_u\), with a fixed choice of the entries used to read the weight. Observing the unit box and its weight at \(P_u x\) gives the following equality.

\[
 d\, C(u)=d^{\,n} C(1).
\]

The left side reads the scaled weight. The right side changes variables on \(n\) measure coordinates. A coordinate is selected, so \(n\geq1\). The assumption \(0<d<\infty\) permits cancellation even if \(C(1)\) is infinite. With one coordinate the factor is \(1\). With three it is \(d^2\). Neither equality determines the starting value \(C(1)\). [General measure identity](../../CleanPeaches/ContentScale.lean) · [One- and three-coordinate checks](../../checks/ContentScaleCheck.lean)

In the community caller the full dimension is \(2+2|\sigma|+|\nu|\). The content therefore leaves exponent \(2|\sigma|+|\nu|+1\). We applied the identity inside the pinned caller and supplied its arithmetic estimate **only at unit box scale**. The estimate at the originally requested scale follows. This step uses the scalar law and product measure; the geometry in the preceding chapter is what put this weighted box in the proof. [Pinned receiving calculation](https://github.com/leanprover-community/riemann-hypothesis/blob/c8c3fcf76daf128cdd40014f2b29c5653057d9a8/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L331-L350) · [Independent comparison patch](../../comparisons/m279/content-scale-caller.patch)

The scale comparison is a separate patch against the original m279 file. Replay it on its own clean worktree using the comparison commands in the [fixed-quadric chapter](FIXED-QUADRIC.md), applying only `content-scale-caller.patch` and checking `StandardQuadrics.lean`. The public release uses stock Mathlib. The remaining arithmetic question is how large the unit-box integral is. The scale identity alone gives no finite bound for it.
