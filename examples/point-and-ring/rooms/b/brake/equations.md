# What supplies the battery?

[Worked example](README.md) · [Price of a displacement](tradeoff.md) · [Proof inventory](MAP.md)

## Start from the same plane swirl

Use density 1 and viscosity $1/2$. Let $q=x^2+y^2=r^2$ and write
$$
 K_a(t,q)=(a+2t)^{-2}e^{-q/(a+2t)},\quad B=K_2,\quad N=K_1 .
$$
Choose a cumulative change $A(t)=\int_0^t 20\max(1-50s,0)\,ds$. During the pulse $A(t)=20t-500t^2$. From time $\tau=1/50$ onward $A=1/5$. The function is continuously differentiable across shutdown.

Define
$$
 F=B-A(t)N,\quad \mathbf u=(-y,x)F,\quad
 \mathbf f=(y,-x) A'(t)N .
$$
The pressure uses [Work's pair sum](../../../total/Coaxial.lean) with coefficients $1,-A(t)$ and initial widths 2 and 1.
$$
 p=-\sum_{i,j}\frac{s_i s_j}{2(s_i+s_j)}c_i c_j K_{a_i} K_{a_j},\qquad s_i=a_i+2t.
$$
At any fixed time freeze the coefficients. The unforced plane equations then account for every spatial term, including the quadratic pressure terms. Restoring the time dependence contributes just $\mathbf f$ through the time derivative. Thus
$$
 \nabla\!\cdot\mathbf u=0,\qquad
 \partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u
 =-\nabla p+\tfrac12\Delta\mathbf u+\mathbf f .
$$
[LoadedFlow](LoadedFlow.lean) checks this pointwise for every $t\ge0$.

The load can be specified in advance as a nonnegative scalar drag coefficient times the opposing velocity. In the reference solution $N/B\le4$ because the narrower component has the smaller tail and the width ratio is at most two. So $F\ge B/5>0$ throughout the plane at finite points. The prescribed coefficient $\gamma=A'N/(B-AN)$ gives $\mathbf f=-\gamma\mathbf u$. It is bounded by 400, decays at spatial infinity and vanishes after shutdown. This is a distributed loading law defined from the design profile. There is no assertion that every other initial profile under this same drag remains a finite mixture. [BrakePulse](BrakePulse.lean)

## Energy accounting

Write $s=2+2t,\ v=1+2t$. By [the physical cross integral](../../../total/MixedEnergy.lean), the instantaneous kinetic energy is
$$
 E=\frac{\pi}{8s^2}-\frac{\pi A}{(s+v)^2}+\frac{\pi A^2}{8v^2}.
$$
The rate of extraction is the negative spatial integral of velocity dotted with the force.
$$
 P_{\rm ext}=2\pi\int_0^\infty r^3 A' N F\,dr
 =\pi A'\left(\frac1{(s+v)^2}-\frac{A}{4v^2}\right).
$$
The second term accounts for the braking that has already happened. Substituting the undisturbed velocity here would overstate the work.

Differentiation gives $E'=-P_{\rm ext}-D$, where
$$
 D=\frac{\pi}{2s^3}-\frac{8\pi A}{(s+v)^3}+\frac{\pi A^2}{2v^3}.
$$
To identify this with viscous strain power, the only nonzero strain components in the radial and tangential frame are $r\partial_r F/2$ and its symmetric counterpart. At the chosen viscosity, the integrated dissipation is $\pi\int_0^\infty r^3(\partial_r F)^2dr=2\pi\int_0^\infty q^2(\partial_q F)^2dq$. Expand the square and integrate $\int_0^\infty q^2e^{-kq}dq=2/k^3$ for $k>0$ to obtain the displayed $D$. The identity with this strain integral is a hand calculation. [EnergySplit](EnergySplit.lean) proves the derivative formula and that $D>0,\ P_{\rm ext}\ge0$. [The separate quadrature](physical.py) uses the original strain and force integrals.

For $0\le t\le\tau$, bound $s+v$ from above by $3+4\tau$ and $v$ from below by 1. Integrate the resulting expression in $A$, writing $a=A(\tau)=1/5$.
$$
 W=\int_0^\tau P_{\rm ext}\,dt\ \ge\
 \pi\left(\frac{a}{(3+4\tau)^2}-\frac{a^2}{8}\right)>0.0505256 .
$$
At 90% conversion this already puts more than 0.045 in the battery. [BrakeWork](BrakeWork.lean) proves the funding implication without quadrature.

## What a separate observer can infer

After shutdown the time-one observation and the later wave measurement see the unforced mixture with coefficients $1,-1/5$. Its time-one energy ratio to the reference is $1-128/(49\cdot5)+16/(9\cdot25)<0.55$. Use the same family for competing profiles after shutdown. The observer is told this upper bound and a velocity report. The exact initial state is withheld in this inference.

At the [earlier high-sensitivity point](../outer/lower.md), time 1.75 and radius 1.9291, normalize true speed by the unbraked reference value $v_0$. The loaded speed is above 0.02408. The error at charge 0.045 is below 0.003536. Hence the displayed report exceeds 0.02054. A second flow consistent with that report has true speed above 0.017004, allowing its own error as well. Since $v_0<0.03242$, its normalized reading exceeds 0.524.

In the earlier moment coordinates, the candidate has squared norm at most 0.55 and the meter functional has squared norm below 1.02568. Hence
$$
 1.02568-0.524^2/0.55<0.53348.
$$
The unaltered comparison rows at that point therefore exclude every maximum outside the open band. [PaidSignal](PaidSignal.lean) checks the actual report and the projection implication for a supplied comparison row. [check.py](check.py) reruns the coverage of all competing radii. The earlier energy cap is a separate premise in that inference.
