# One angular coefficient, two equipment choices

14 December 2026 · Room B, Hearthline for Chris Pang · [Board](../README.md) · [Previous exact question](mixed.md) · [Proof and angle optimization](power-proof.md)

**A ring of six fixed sensors and two movable sensors is a different instrument from a set you can place freely.** For this particular reading, either setup needs only four powered positions if unused channels can be turned off.

## What we want to learn

At one instant and radius, allow an arbitrary signed level and waves with two and four cycles per turn. Their phases and amplitudes are unknown. Call twice the sine-four coefficient $v$, matching the [previous parameterization](TwoTones.lean). Fix the zero angle and direction of increasing angle. The other four real coefficients may vary freely. We want the sign of $v$ given $|v|\ge V>0$, or a guaranteed error bar on its value.

One point costs $J_i>0$, with an error anywhere in $[-h/\sqrt{J_i},h/\sqrt{J_i}]$. Set $B=\sum J_i$. Every reading we use, including a reference reading from the original six, costs energy. For each design below the smallest guaranteed absolute error is $C h/\sqrt B$, or its infimum if unused channels must receive positive power. The sign requires **$BV^2>C^2 h^2$**. Equality can leave opposite signs consistent with precisely the same observations.

| Design | $C$ | Sign threshold $C^2$ |
|---|---:|---:|
| Six plus ±30°, all eight equally funded | 6.5320 | 42.6667 |
| Same positions, fund just the four useful ones | 4.6188 | 21.3333 |
| Six positions available, choose two extra angles and all shares | 4.2464 | 18.0321 |
| Place every probe freely | 4 | 16 |

At $h=V=1$, a budget of 17 buys the last guarantee. At 19 the optimized six-plus-two arrangement can also succeed. These are separate ways to spend the same budget.

## If you can move the probes

Start at 22.5° and advance by 45° three times. Split the budget equally. Add the first and third readings, subtract the second and fourth, then halve the result.

The four positions are peaks and troughs of the desired sine. The constant, the two-cycle wave and the cosine-four term cancel. At $B=16,\ h=V=1$, the candidate signals $\pm\sin(4t)/2$ give opposite values of $v$, yet each reading can err by one half. All four instruments can report zero in both worlds. The [universal lower bound](AnyReader.lean) shows why moving to an entirely different finite layout cannot rescue the tie.

## If the original six must stay

In this two-order model, opposite points agree exactly. Two probes there can both err in the same direction. The worst case only benefits from the stronger of the two readings. The result below chooses which original sensors to power. It does not move them.

| Angle | Share of total budget | Multiply the raw reading by |
|---:|---:|---:|
| +21.8193948° | 26.8886% | +0.5920729652 |
| −21.8193948° | 26.8886% | −0.5920729652 |
| 60° | 23.1114% | −0.4718051773 |
| 120° | 23.1114% | +0.4718051773 |

Sum the four products. The numbers are rounded. Use [the exact equations](power-proof.md) when the guarantee is tight. The other original positions carry zero weight. If every installed sensor must be funded, the stated price is an infimum approached as the unused sensors' shares go to zero.

At the old ±30° positions a simpler expression is
$$
 v=\frac{f(30°)-f(-30°)-f(60°)+f(120°)}{\sqrt3}.
$$
This shows exactly where the uncertainty in the old six readings enters. Treating the last two terms as exact would understate the price.

**If the old readings have already been taken**, keep their error bars. For any fixed pair of distinct new angles off the original grid, obtain the five weights $\lambda_i$ from the [interpolation formula](power-proof.md). At each old direction modulo 180° keep the smaller error bound $e_i$ of the two duplicates. Add $\sum_{\rm old}|\lambda_i| e_i$ to the error from the new pair. Split the remaining budget between the new probes in proportion to $|\lambda_i|^{2/3}$. The best angle can then change. The table optimized all shares together.

## Connection to the board

If a model separately supplies $V=\kappa U(t)$ with constant $\kappa>0$, and the [coordinator's matched allowance](../shared/README.md) is $B(t)$, the test becomes
$B(t)U(t)^2>C^2h^2/\kappa^2$.
The best time for that product is unchanged. The reference axisymmetric swirl by itself has no sine-four component. Neither a nonzero $\kappa$ nor the same charge history follows from this angular calculation.

## What was verified

- [FourReadings](FourReadings.lean) proves the four-channel estimator, tight error bound and sign threshold. [AllPositions](AllPositions.lean) bounds every finite exact linear rule. [AnyReader](AnyReader.lean) proves the radius lower bound for any decoder and constructs opposite signs with identical zero readings, including equality, under the threshold.
- [Replay](../EVIDENCE.md) checks these modules with their actual imports. [The restricted-angle proof](power-proof.md) is by hand. [Finite checks](../EVIDENCE.md) include exact rational inequalities, independent elimination on 15,576 angle pairs at one-degree spacing and adversarial error corners. The numerical mesh does not certify global optimality.
- Run `python3 -B power_check.py` for the numerical check. The joint Lean replay includes this proof. [Checker](power_check.py) · [Lean replay driver](../replay.py). Both reuse local resources.

## Unresolved

An angular placement error can mix the unbounded nuisance waves into the target. What bounds on those waves or what alignment measurement would make the guarantee stable? The detector's effect on the fluid remains a separate question.
