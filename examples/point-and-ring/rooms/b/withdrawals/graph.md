# When does a log of pressure and turn readings force the reference?

[Human version](README.md) · [Positive implication in Lean](Directed.lean) · [Earlier single-pressure result](../pressure/argument.md)

## Specify the readings

Use finite signed mixtures of the [board’s concentric Gaussian solutions](../../../total/Coaxial.lean) with density one, viscosity $1/2$, and pressure zero at infinity. The pressure deficit and the signed, unwrapped center turn are
$$
 D_s(F)=\frac12\int_0^\infty F(s,q)^2\,dq,\qquad
 I_{ab}(F)=\int_a^b F(t,0)\,dt .
$$
The rate is the transverse velocity derivative at the center. All times are nonnegative. Take $B=G_2$, and $H=F-B$. Assume a finite set of the following limits with nonnegative allowances.

- Pressure upper bounds $D_s(F)\le D_s(B)+u_s$.
- Signed turn upper bounds $I_{ab}(F)\le I_{ab}(B)+w_{ab}$. Reverse the endpoints to encode a lower bound. Two opposite inequalities can enforce an equality.

Take only zero-allowance edges in the graph. A pressure at $s$ gives the distinguished edge $s\to m(s)=1+2s$. A turn upper bound at $(a,b)$ gives $a\to b$. Multiple instruments may give the same edge. A withdrawal removes only the corresponding support.

**Criterion.** The log forces the reference, and equivalently guarantees the open band $(1,3)$ for the fastest radii at time 3, exactly when there is a directed cycle containing a pressure edge. Without one, a compatible finite signed mixture can have every maximizing radius beyond any prescribed finite distance.

The converse permits arbitrarily many finite components and arbitrarily large coefficients and energy. No pressure lower bounds enter it. An exact pressure value also gives an upper bound and so the positive implication remains sufficient. Exact preservation of additional pressure equalities is a different constraint.

## A return path forces equality

Let $v_s=2+2s$. The [pressure cross term](../pressure/argument.md) gives the exact identity
$$
 \frac{v_s^2}{2}D_s(H)+I_{s,m(s)}(H)
   =\frac{v_s^2}{2}(D_s(F)-D_s(B)).
$$
Consequently a pressure edge implies $I_{s,m(s)}(H)\le0$, strictly negative unless $H=0$. A zero squared norm forces equality at time $s$ by continuity. For finite mixtures the whole history follows by combining equal widths and removing the slowest-decaying exponential successively at infinity. The time-$s$ widths $a+2s$ are distinct when the starting widths are distinct.

Each turn edge also has $I_{ab}(H)\le0$. The sum of these integrals along a closed path is zero, since they integrate the same signed rate. If any pressure edge is present it must be an equality and the reference follows. A loop of turns alone has no such consequence.

For positive allowances one can still sum around a chosen directed cycle:
$$
 \sum_{\text{pressure }s}\frac{v_s^2}{2}D_s(H)
 \le \sum_{\text{pressure }s}\frac{v_s^2}{2}u_s+\sum_{\text{turn }ab}w_{ab}.
$$
For the three slips in the example this becomes $2D_0(H)+8D_1(H)\le2u_0+8u_1+w$, as checked by `three_budget`. A small norm alone does not exclude an arbitrarily remote peak in the uncapped family.

## No such return path leaves room

The following constructive converse is a hand proof.

**1. Make every active pressure strictly slack.** Collapse the strongly connected components of the zero-allowance graph. No pressure edge is internal to a component. Give each component a real level $h_t$, increasing strictly along every intercomponent edge and constant within each component, by topological ordering. Include as isolated vertices the remaining endpoints of the finite log.

If $J$ is a signed mixture, write
$$
 A_t(J)=\sum_j\frac{c_j}{2(a_j+2t)},\qquad I_{ab}(J)=A_a(J)-A_b(J).
$$
These levels can be interpolated exactly. Choose as many distinct positive widths $a_j$ as there are distinct times. To solve $A_t(J)=h_t$, let $D(x)=\prod_j(x+a_j)$ and interpolate a polynomial of degree less than the number of times with $P(2t)=2h_tD(2t)$. Partial fractions of $P/D$ give $c_j=P(-a_j)/D'(-a_j)$. This is a fixed linear map on the finite data. If there are no vertices, use zero.

For each active pressure $I_{s,m(s)}(J)<0$, and the active turn rows have $I_{ab}(J)\le0$. Perturb the reference to $F_0=B+\lambda J$ with a sufficiently small $\lambda>0$. In each active pressure difference the linear term $2\lambda I_{s,m(s)}(J)/v_s^2$ is strictly negative and dominates $\lambda^2D_s(J)$. Every turn bound holds, and all initially slack readings stay within their allowances by continuity. Thus there is a compatible flow with **strict room in every pressure upper bound**.

**2. Put a peak outside a chosen disk.** Fix an arbitrary disk $r\le R$. For $x=2^{-y}$, the nonnegative functions $f_n(y)=[4x(1-x)]^n$ peak at $y=1$ and have squared-integral norm tending to zero. Indeed $f_n^2\le16\cdot2^{-2y}$ and the pointwise limit is zero except at one point. They are finite signed exponential sums $\sum b_j e^{-\mu_j y}$.

Choose amplitude $C$ greater than the maximal speed of $F_0$ on the disk at time 3 by at least two units. Add the initial angular factor $J_L(0,q)=(C/L) f_n(q/L^2)$. Its physical widths are $L^2/\mu_j$ with strengths $C b_j(L^2/\mu_j)^2/L$. For fixed $n,C$ and bounded times,
$$
 (L/C)J_L(t,L^2 y)=\sum_j b_j(1+2t\mu_j/L^2)^{-2}
       \exp[-\mu_j y/(1+2t\mu_j/L^2)] .
$$
This converges in squared integral and locally uniformly to $f_n(y)$ as $L$ grows. For sufficiently large $L$, a fixed finite sum of exponentials of rates $\mu_j/2$ dominates it. Hence $D_s(J_L)\to(C^2/2)\int f_n^2$. By Cauchy the perturbation of the existing pressure can be made as small as needed, including its cross term. Choose $n$ first, then $L$. The speed contribution at $r=L$ tends to $C$, and throughout the disk it tends uniformly to zero.

**3. Keep every recorded turn exactly unchanged from $F_0$.** The individual primitive values of $J_L$ can be large. Their differences at the finite endpoints are $O(1/L)$ because the angular factor on the axis is $O(1/L)$ over the bounded time range. Interpolate another mixture $K_L$ on the same fixed widths used in step 1 with
$$
 A_t(K_L)=A_0(J_L)-A_t(J_L).
$$
Every coefficient is $O(1/L)$ for fixed $n,C$. The correction has vanishing pressure, speed and cross effects at the finitely many tests. Its speed at $L$ tends to zero as well. Now $I_{ab}(J_L+K_L)=0$ identically at the endpoints. The strictly slack pressure bounds survive. The enlarged flow beats every point of the disk at a radius outside it. Continuity and Gaussian decay imply existence of a maximum.

This proves necessity even when some turn edges are exact equalities. It does not assume the same challenger must work for every increasing disk or every later choice of measurements.

## Checks

[clock.py](clock.py) tests all 32,768 choices of directed turn and pressure edges on times 0, 1, 3, 7. It compares graph reachability with repeated relaxation of endpoint inequalities. It interpolates every distinct feasible level assignment encountered using rational arithmetic. These tests sample the mechanism. The general converse is the argument above.
