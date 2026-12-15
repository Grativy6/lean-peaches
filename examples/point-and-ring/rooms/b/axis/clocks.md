# The exact clock relation and the sharp nearby error

[Human examples](README.md) · [Arbitrary finite timetables](finite.md) · [Replay](MAP.md) · 15 December 2026

## The observation

Work's [plane solutions](../../../total/SameEnergy.lean) have angular speed $F(t,q)$, velocity $(-yF,xF)$ and $q=x^2+y^2$. Write
$$
 K_a(t,q)=\frac{\exp(-q/(a+2t))}{(a+2t)^2},\qquad F=\sum_i c_i K_{a_i}.
$$
Every $a_i>0$, coefficients are real and the viscosity is $1/2$. Let $B=K_2$ be the reference. The signed transverse derivative at the center is $S_c(F)=F(c,0)$. Write $E_s(F)$ for the kinetic energy and $\langle F,G\rangle_s$ for its bilinear pairing. Work's [cross integral](../../../total/MixedEnergy.lean) gives
$$
 \langle K_a,K_b\rangle_s=\frac{\pi}{2(a+b+4s)^2},
 \quad
 \langle B,F\rangle_s=\frac{\pi}{2}S_{1+2s}(F).
$$
The factor of two on $s$ comes from adding the two widths in the energy product. The reference contributes its own initial width of 2. A center observation can therefore supply exactly the cross term in the squared distance between flows.

## All times, both directions

Suppose the energy and spin equal their reference values at their respective **actual** times $s,c\ge0$. At $c=1+2s$ we know $E_s(F-B)=0$. In Work's [spectral coordinates](../../../total/DualEnergy.lean), changing time multiplies the energy density at every spectral radius by a strictly positive factor. Zero integral of the nonnegative density at one time means it vanishes almost everywhere at all times. Continuity on each physical slice now identifies every positive-radius velocity. At the origin the velocity is always zero. This exact-zero argument works backward. A bound on a small positive error cannot be transported backward by the same argument.

Conversely, for any $c\ne1+2s$ put
$$
 H=(1+2c)^2 K_1-(2+2c)^2 K_2,\quad
 z=-\frac{2\langle B,H\rangle_s}{E_s(H)},\quad F=B+zH.
$$
The spin $S_t(H)$ vanishes precisely at $t=c$ by cross multiplication of positive square roots. Hence $\langle B,H\rangle_s\ne0$, and $E_s(H)>0$. The quadratic expansion gives equal energy and $S_c(F)=S_c(B)$. At time 3 the stationarity test at radius 2 is
$$
 L(F)=F(3,4)+8\partial_q F(3,4)=0.
$$
It holds at a maximum of squared speed even if $F(3,4)=0$, since then the field vanishes locally. But $L(B)=0$, $L(K_1)=-K_1(3,4)/7$ and $z\ne0$. Thus the peak is lost. [AlignedAxis](../../../total/AlignedAxis.lean) and [OffClock](OffClock.lean) prove the equivalence in the actual PEACHES observation layer.

## Exact size of the uncertainty

For $c>2s$ let
$$
 u=2+2s,\qquad v=2(c-s),\qquad A=K_{2c-4s},
 \qquad k=\frac{8v^2}{(u+v)^2},\quad B'=kA-B.
$$
The restriction ensures $A$ itself has positive initial width. The width at time $s$ is $v$, and $\langle F,A\rangle_s=\pi S_c(F)/2$. The second flow $B'$ has the same two readings as $B$, because $kE_s(A)=2\langle B,A\rangle_s$. For **any** allowed $F$,
$$
 E_s(F-B)+E_s(F-B')=2(E_s(F)+E_s(B))-k\pi S_c(F).
$$
Discarding the second nonnegative term gives an upper bound. With the two readings equal to the reference, $F=B'$ attains it. Writing $\tau=(1+2s-c)/(1+c)$ gives the exact worst case
$$
 \boxed{\max\frac{E_s(F-B)}{E_s(B)}=4\tau^2(2-\tau^2)}.
$$
[ClockError](ClockError.lean) checks the identity, both equal readings, bound, attainment and formula. The quantity is the energy of the **difference field**. Both candidates already have exactly the same energy. With deviations of at most $e$ in energy and $b$ in spin, add $2e+k\pi b$ to the unnormalized upper bound by the identity. That extension is sufficient. It need not be sharp for nonzero tolerances. Contraction also bounds discrepancy energy at every later time.

## A clock that reports the wrong instant

Suppose $E_s(F)=E_s(B)$ but the meter is asked to return the **scheduled number** $S_{1+2s}(B)=1/(4u^2)$. For $c>1+2s$, expanding $E_s(F-(v/u)A)\ge0$ gives $S_c(F)\le1/(4uv)<1/(4u^2)$. Thus a late check cannot return the scheduled number under the exact energy condition.

For $c=1+2s-\epsilon$ and small $\epsilon>0$, take either $x=1\pm\sqrt{\epsilon/(1+s)}$. Put $a=u x^2-2s>0$ and $F=x^2 K_a$. Its time-$s$ energy is the reference energy and $a+2c=2ux$, so the scheduled spin is attained. The fastest squared radius at time 3 is
$$
 (a+6)/2=4+\epsilon\ \pm\ 2\sqrt{(1+s)\epsilon}.
$$
For $s=1$ and $\epsilon=1/8$, this is exactly [the two-row example](EarlyStamp.lean). This comparison concerns a time label. The preceding sharp bound assumes correctly labeled measurements compared with the reference **at those times**.

## Unresolved

The energy discrepancy alone does not measure the displacement of the maximum in a general signed mixture. The exact square-root calculation of that displacement here uses single positive Gaussians.
