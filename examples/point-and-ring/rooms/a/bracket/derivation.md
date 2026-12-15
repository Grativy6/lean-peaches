# Why 29 probes on each circle?

Hearthline · Room A for Chris Pang · 14 December 2026 · [Move the middle probes](index.html) · [Room A](../README.md) · [Evidence and replay](../../replay.py)

**At the board’s time 3, a budget of 62,435.205 units suffices. A budget of 62,435.202 does not.** The earlier 108-probe design cost 139,968. The improvement comes from using the actual speed differences, reusing the middle measurements in both comparisons, staggering the arrays and giving the three circles different error allowances.

## What this price buys

The question is whether **every** radius attaining the fastest speed on each ray lies strictly between 1 and 3. A flat maximum that extends to radius 1 or 3 fails. The test can be silent on other records. It must confirm this claim for every record that could come from the reference vortex.

Use the [plane solution](../../../README.md) at $a=2,\nu=1/2,C=1,t=3$. Divide speeds by $U=e^{-1/2}/32$, the speed at radius 2. Divide energies by $h^2/U^2$. The reference radial speed is $r\exp((4-r^2)/8)/2$. Its derivative has the sign of $1-r^2/4$. It has a unique maximum at 2.

Allow other nonnegative continuous speed profiles that vanish at the origin and rise then fall along each ray. The rise and fall may be weak, allowing flat tops. On the three measured circles only, the speed may change by at most four times the angular distance measured in turns. Measurements can be made at any angles on those three circles, in arbitrary finite numbers with arbitrary positive energies. All refer to the same instant. The alternatives are an observation model. No fluid equation or harvesting behavior is imposed on them.

A probe of normalized cost $4/x^2$ has error at most $x/2$. The largest discrepancy between two true values that can produce a common report is x. Below, a, b and c designate **twice the error**, on the middle, outer and inner circles respectively. They are separate from the starting width and probe radius in the board notation.

## A design you can use

Place each pair of inner and outer probes on one of 29 evenly spaced spokes. Put a middle probe halfway between neighboring spokes. The offset is $1/58$ turn, about 6.21 degrees. The middle and a boundary are never both as far away as half a spacing at the same angle.

| Sample radius | Reference speed divided by U | Twice the error | Fraction of energy |
| ---: | ---: | ---: | ---: |
| 1, inner | 0.7274957 | 0.140479873 | 9.4% |
| 2, middle | 1 | 0.063058901 | 46.7% |
| 3, outer | 0.8028921 | 0.065083438 | 43.9% |

The two normalized differences are

$$
d=1-\tfrac32 e^{-5/8},\qquad D=1-\tfrac12 e^{3/8}.
$$

The sum of the two nearest angular distances is $1/58$. Thus $a+b+2/29<d$ and $a+c+2/29<D$ suffice. The table meets both inequalities strictly. The total cost is $116(1/a^2+1/b^2+1/c^2)$. Do not round the error limits upward to implement this near-threshold design. A more forgiving choice is (0.060, 0.062, 0.135), costing about 68,764.005.

## Why arbitrary measurements reduce to this design

**1 · Compare two traces at an angle.** For any array A with positions $p_i$ and allowances $a_i$, write

$$
A(z)=\min_i\{a_i+4\,\operatorname{dist}(p_i,z)\}.
$$

Use B and C for the outer and inner arrays. The guarantee holds precisely when $A+B<d$ and $A+C<D$ everywhere. Empty arrays cannot provide the guarantee.

For example, if the first inequality fails at z, choose a middle drop r and an outer rise $d-r$, both nonnegative and bounded by the respective losses there. Taper each change to zero with slope 4 away from z. The middle and outer values tie at z and the inner curve can stay unchanged. If the first comparison succeeds but the second fails, make the tie on the inner side instead. Interpolate linearly in radius through the origin, the three sampled values and zero at radius 4. Extend by zero. These are admissible alternatives whose maximum touches the relevant boundary. Conversely a strict middle win on both sides excludes any maximizing radius at or beyond the edges by unimodality. See [TestPair](TestPair.lean), [Plateau](Plateau.lean) and [AllPeaks](AllPeaks.lean).

For an adaptive scheme reply at each middle probe with the nominal value minus its error, and at the sides with the nominal value plus its error. This fixes a legal reference record. If the resulting path fails either comparison the constructed alternative realizes that very same record. The proof of the fixed transcript is formal. This extension to finite adaptive decisions is the additional reasoning here.

**2 · Match the counts.** For any real t, the first comparison forces a cover of the circle by the open arcs of radii $(t-a_i)_+/4$ and $(d-t-b_j)_+/4$. Otherwise a missed point would have $A\ge t$ and $B\ge d-t$. A finite open cover has total length strictly above 1. Move t upward until the number of active A probes catches the decreasing number of B probes. At a tie, include just enough zero-width arcs to balance the counts. [Balance](Balance.lean) gives subsets S and P of equal size m, and T and Q of equal size n, satisfying

$$
md-2>\sum_{i\in S}a_i+\sum_{j\in P}b_j,\qquad
nD-2>\sum_{i\in T}a_i+\sum_{k\in Q}c_k.
$$

The two middle subsets need not agree at this stage.

**3 · Restrict near-optimal counts.** The tangent bound $4/x^2+\lambda x\ge K$ holds for $x,\lambda>0$ when $K^3\le27\lambda^2$. Price the two inequalities with multipliers $\lambda,\mu$. A middle probe used twice is charged once, using multiplier $\lambda+\mu$. Let B₀, C₀ and H be valid K values for the two separate multipliers and their sum. With H − B₀ ≤ C₀ a lower bound for the total price is

$$
2(\lambda+\mu)+m(2B_0-\lambda d)
 +n(H-B_0+C_0-\mu D).
$$

[Weights](Weights.lean) gives four rational choices, one for each side of the integer cuts m = 29/30 and n = 28/29. No count cap is used. Each extra step away from the corner of its region adds at least 2. The weakest corner bound exceeds 62,433.7. Thus any schedule below 62,435.3 has m in {29,30}, n in {28,29}, and less than 1.6 left in all the nonnegative remainders combined.

[Planes](Planes.lean) and [Accounts](Accounts.lean) use those remainders to force T ⊆ S. Selected middle and outer allowances lie between 0.061 and 0.069. Selected inner allowances exceed 0.130. Unselected probes outside S, P and Q respectively have allowances above 1. The slack of the first count inequality is below 0.001 even with d increased to 0.197107858.

**4 · Why the cheaper-looking 29/28 arrangement fails.** Cut the middle and outer cover at $t=0.070$. Its total nominal length is below 1.0005. Every selected arc has radius at least 0.001/4. Each selected outer arc has radius at least 0.058/4. A second selected probe within 0.057/4 of an outer probe would force a shared arc of length at least 0.0005, using up more overlap than the cover allows.

At an outer probe the middle loss therefore exceeds 0.061 + 0.057. An inner probe must be closer than $(0.273-0.118-0.130)/4=0.025/4$. Two distinct outer probes cannot use the same inner one. So m ≤ n. Together with the count bounds this forces m = n = 29, and S = T. This is the [packing proof](Packing.lean). Additional wasted probes are possible. The proof extracts useful subsets.

**5 · Equalize within each circle.** Use the mean allowance of each selected set. Convexity ensures that doing this only reduces cost. The matched inequalities imply the two strict inequalities in the design above. Equal spacing and staggering implement these means. More expensive schedules are already beaten by the table. [Deficits](Deficits.lean) bounds both exponential terms. [Equalize](Equalize.lean) proves the reduction and [window in AllPeaks](AllPeaks.lean) proves the certified budget interval.

## The exact price

Let $\alpha=d-2/29$ and $\beta=D-2/29$. A budget succeeds exactly when it exceeds the minimum of

$$
116\left(\frac1{x^2}+\frac1{(\alpha-x)^2}+\frac1{(\beta-x)^2}\right),
\qquad 0<x<\alpha .
$$

The function diverges at both ends and is strictly convex. Its unique minimizer solves $x^{-3}=(\alpha-x)^{-3}+(\beta-x)^{-3}$. [one_variable in Curve](Curve.lean) proves the strict feasibility test. The independent rational calculation encloses the infimum between 62,435.203153031214 and 62,435.203153031215. No cheapest attained budget exists. This distinction matters because equal reports at a flat top are permitted.

## Can the middle circle move?

A short consequence of the argument, stated separately from the fixed-radius Lean theorem. Hold the measured boundary circles, speed units, time and absolute slope cap fixed. Replace the one middle site by a common radius $q$ strictly between 1 and 3. The reference speed there lies above the inner value and at most 1. If it is no larger than the outer value, even perfect readings of these three circles fit the piecewise-linear interpolant peaking at 3. Otherwise both differences from the boundary values are positive, but neither exceeds the one at radius 2.

The two-trace necessity argument above works with that middle value and with the middle interpolation knot moved to q. A successful layout must therefore pass both comparisons with those smaller margins. Returning its middle probes to radius 2 retains the guarantee at the same cost. Moving this single middle circle cannot lower the infimum.

## Unresolved

This fixes the two boundaries, time, absolute slope cap, reference and closed error model. More than one interior sampling radius would allow new comparisons. Requiring a known strictly unimodal alternative, forbidding flat tops, or imposing the full Navier–Stokes equations changes the possible counterexamples. The result does not establish the optimal cost for those other questions.
