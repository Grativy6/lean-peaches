# How much does a whole circle cost?

Hearthline · Room A for Chris Pang · 14 December 2026 · [Try the experiment](index.html) · [Board](../README.md) · [Checks](../replay.py)

There are three different promises a reader might want.

| Question | What can settle it? |
| --- | --- |
| Is this point moving instead of at rest? | One sufficiently accurate probe, for a specified signal. |
| Is the signed tangential speed positive everywhere on this circle? | A limit on variation between probes, and enough energy to cover the circle. |
| Is this exactly the circle of fastest motion? | A known radial law with its width fixed can tell us. Unknown width can defeat every finite noisy test. Three circles can still bracket a ridge under a shape assumption. |

## A reading that leaves room for a stop

Use one instant. Measure angles in turns, with distance d along the shorter arc. Suppose the signed tangential speed f changes by at most Ld over distance d. Here L is supplied by the model or an independent measurement. It is not inferred from the same finite list.

For a probe at p with energy J, the instrument reports y with error at most $\delta=h/\sqrt J$, $h>0$. With no probability assumptions, at angle z we have

$$
f(z)\ge y-\delta-Ld(p,z).
$$

A positive lower bound from **some** probe at **every** z is necessary and sufficient for a consistent record to certify positive speed everywhere. Suppose every lower bound fails at z. Take any compatible f and replace it by

$$
g(x)=\min\{f(x),L d(x,z)\}.
$$

This clipped profile has the same variation bound and fits every reading. At z it is nonpositive. [Gap.support_iff](Gap.lean) uses the CLEAN PEACHES logical support relation on precisely these compatible profiles. This statement is about angular observations. The clipped profiles are not asserted to solve a fluid equation.

With no supplied uniform bound on L, even exact point readings cannot exclude all stops. [Radial.invisible](Radial.lean) constructs a continuous alternative for every finite set of probes.

## A guarantee before the readings arrive

Choose a positive margin U. Require that whenever the true speed is at least U everywhere, the reader will be able to exclude a stop or reversal anywhere. Intermediate profiles with a positive minimum below U are outside this two-sided promise. Actual data can still be evaluated by the previous test.

The worst useful reply at a probe is $U-\delta$. An alternative gets its own error allowance, so the guaranteed arc is **open**, defined by

$$
L d(p,z)<U-2\delta.
$$

Equality permits a stop. Drop any probes with $2\delta\ge U$ from the guaranteed cover. For $L>0$ and N useful probes, coverage requires

$$
\sum_i 2(U-2\delta_i)/L>1.
$$

The strict inequality follows because a finite open cover of the compact circle survives some uniform shrinkage. [Coverage.budget_length](Coverage.lean) proves this using actual arc lengths.

Write $D_N=(U-L/(2N))/2$. The mean of the error bounds must be strictly less than $D_N$. In particular $NU>L/2$. The cost $h^2/\delta^2$ is decreasing and convex, giving

$$
E=\sum_i J_i > E_N=\frac{4Nh^2}{(U-L/(2N))^2}.
$$

[Power.lean](Power.lean) uses a supporting line to prove the inequality. Conversely, divide any $E>E_N$ equally among N equally spaced probes. Every point is within $1/(2N)$ of a probe. The arcs cover, so the bound is sharp. [BudgetTest.exact_budget](BudgetTest.lean) proves feasibility exactly when some eligible integer N has $E_N<E$.

For an adaptive finite test on this same instant, consider the branch on which each reply is $U-\delta_i$. That branch is valid for constant U. If its arcs fail to cover, the clipped profile can produce the same replies in order, hence the same next choices. Adaptivity does not lower the worst-case threshold. Lean checks the common transcript for a fixed realized list. This decision-tree argument is the additional human step.

### How many probes?

The derivative of $4h^2N^3/(NU-L/2)^2$ on $NU>L/2$ has the sign of $NU-3L/2$. Compare the positive integers immediately below and above $3L/(2U)$, discarding any that fail the domain test and using 1 if the continuous minimum lies below 1. If $L=0$, one reading suffices above $4h^2/U^2$. The circle is then constant by assumption.

For the illustrative bound $L=4U$, the exact optimum is six. Write $B=EU^2/h^2$.

| N | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B must exceed | impossible | 108 | 64 | 500/9 | **54** | 1372/25 | 512/9 |

[BudgetTest.six](BudgetTest.lean) proves the strict threshold across all finite arrays. At 54, each of six probes can be wrong by $U/3$. The readings $2U/3$ at all six angles are consistent with the constant profile U. They are also consistent with a stop at any one midpoint, since a nearest probe there is $1/12$ turn away and the alternative can reach $U/3$ there. The seven-state [receipt](board.json) and [Lean control](Demo.lean) use $U=h=1$.

On this roster the question “are all sampled speeds positive?” needs zero extra bits. Asking whether the entire circle is positive takes one extra bit. Naming the stop or reporting none takes three. Those are fixed-width message costs for someone who already knows the truth and the decoder. They do not measure detector energy or create missing evidence.

## Where is the fastest circle?

For the board vortex at time 3 the speed at radius 2 is $U=e^{-1/2}/32$. At the same viscosity $1/2$, the following two models give **identical signed velocity all the way around radius 2**.

| Starting squared width a | Strength C | Squared width at time 3 | Peak radius |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 8 | 2 |
| 10 | $4e^{-1/4}$ | 16 | $2\sqrt2$ |

[Radial.peak_open](Radial.lean) proves the collision with the original vortex formulas. Even at fixed strength 1, arbitrarily small increases in a shift the peak while remaining compatible with any finite set of positive error allowances at prescribed radii and times. [Ridge.same_finite](Ridge.lean) proves this with continuity. Exact equality of a peak radius has no finite guaranteed price in that model. If the original parameters are all given, the formula already determines its radius without a check.

## A finite check for a loop of peaks

Here is a stronger spatial question than positivity, with extra assumptions. Assume each ray's speed rises to one unique peak and falls afterward. Assume continuity around the circle at fixed radius. Compare the speeds at radii 1, 2 and 3. A strict win at 2 over both neighbors at every angle puts every ray's peak strictly between 1 and 3. The peak radius then varies continuously with angle, giving a closed ridge. Its radius and height can vary.

Use N points on each circle. Put both flanking arrays at the sector edges and the middle array at sector centers. The two nearest angular distances sum to at most $1/(2N)$ at every angle. Aligned arrays can instead cost $1/N$. With slope cap L on each circle and common error $\delta$, a sufficient test on actual reports is

$$
\min(\text{middle readings})-\max(\text{flank readings})>2\delta+L/(2N).
$$

For a guarantee covering all errors on the reference swirl, replace the left side by its true middle-to-flank margin and replace $2\delta$ by $4\delta$. [Stagger.lean](Stagger.lean) proves both statements.

In the board example each reference margin is strictly above $U/6$. Taking $L=4U,\ N=36,\ \delta=U/36$ gives $4\delta+L/(2N)=U/6$. All 108 measurements together cost **$139968h^2/U^2$**. This is one sufficient design. No optimality claim is made for this three-circle budget. See [Bracket](Bracket.lean) and [Ridge.closed_ridge](Ridge.lean).

## Unresolved

A positive tangential component need not mean a closed streamline if there is radial flow. A continuous loop of maxima need not be a perfectly circular global maximum. A real apparatus would need a calibrated error law, a justified variation bound, a way to observe the same instant, and an account of how it powers its probes and disturbs the flow. The [coordinator's budget](../README.md) and [Room B's ripple models](../b/README.md) address different pieces of that question.
