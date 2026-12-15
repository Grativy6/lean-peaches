# An outside competitor below 23,763.93994

[Result](README.md) · [Kernel estimates](heat.md) · Exact arithmetic · Independent control

The two readings are the exact pressure $P=(1+\epsilon)/256$ and signed turn $T=z/16$, with $\epsilon=10^{-6}$ and $z=1-\epsilon$. Use the [notation of the lower bound](lower.md). Here we construct one actual finite signed mixture. The number of terms may be large.

## The central part

Let $E_h(q)=e^{-q/(2h)}$, $K=E_y-E_x$ for $x=21/16,\ y=77/16$. Write $p_h=\langle E_h,K\rangle_0/2$. The time-one central profile is
$$
 C_1=zB_1+\sum_h d_h(E_h-p_h K).
$$
The 32 rational pairs $(h,d_h)$ are [listed in outside.py](outside.py). Each $h>1$, so a term $dE_h$ at time 1 comes from a starting width $2(h-1)$ and strength $4dh^2$. The projection removes any turn change. These small corrections in the **resulting profile** lower the speed the far ring must beat. Individual signed coefficients can be large.

The elementary identity $\langle E_h,E_j\rangle_0=2hj/(h+j)$ and the initial energy pairing give
$$
 s_0=\|C_1-zB_1\|_0^2\in(7.85495013,7.85495014)10^{-14},
 \qquad E(C)<0.297255 .
$$
In particular $\|C_1\|_0^2=z^2/128+s_0$.

The [local heat derivative bounds](../fixed-clock/rounded.md) give a uniform signed speed error from $zB$ at most $r\sqrt{s_0}/2$ and derivative error at most $\sqrt{1+r^2/2}\sqrt{s_0}/2$. Up to radius 2.9 the nominal speed is increasing. Its value at 2.9 plus the error is below $M=0.040798975703$. From 2.9 through 3 the signed speed is positive by the two nominal endpoint values, the single-peak proof and the error estimate.

Throughout this latter interval the nominal second derivative is below $-0.009$, and the absolute nominal derivative at $r_0=2.92588$ is below $3\cdot10^{-8}$. Taylor’s inequality for $zB$ and the first derivative bound for the error imply
$$
 V_C(r)\le V_C(r_0)+\frac{(3\cdot10^{-8}+\sqrt{5.5s_0}/2)^2}{2\cdot0.009}<M .
$$
The last step evaluates the actual signed sum only at one fixed point. The enclosed upper bound is below 0.0407989756982.

## Adding the distant part

Set $R=730736.731$. Use the polynomial in [the lower argument](lower.md) with $l=1.20882$. This time use the coefficients $q_j$ of $p_l$ itself, without the leading factor $l$. Set
$$
 Z_0=\sum_{j=0}^{10}q_j L_{3+2j},\qquad Z_1=\sum_{j=0}^{10}q_j L_{4+2j}.
$$
The formula for $Z_1$ is exact by the semigroup law. Remove its turn by replacing $Z_0$ by $\widehat Z_0=Z_0-T(Z)K_0$, where $K_0=16B_0$ evolves to $K$ and has turn 1. The [cross-term estimate](heat.md) makes this correction negligible in the comparisons below.

Try $F_0=C_0+t\widehat Z_0$ with
$$
 t_-=741602.04975\le t\le741602.05000=t_+ .
$$
Every member has the prescribed turn. The [moment bounds](heat.md) give numbers $a,b_-,b_+,c$ satisfying
$$
 R\|Z_0\|_1^2\le a,\quad
 b_-\le R^3\|Z_1\|_0^2\le b_+,\quad
 R\langle Z_0,L_3\rangle_1\ge c.
$$
The third quantity controls signed speed at $R$. The comparison uses the same $R$ for every term. In particular, the first correction of each signed double sum is evaluated before adding error bounds.

Here are the strict tests, with $b_0=(3\epsilon-\epsilon^2)/128$. The [checked output](../../EVIDENCE.md) reserves $10^{-30}$ per line for the negligible cross and projection errors.

| Test | Checked clearance |
|---|---:|
| $b_0-s_0-t_-^2 b_+/R^3>0$ | $>6.0\cdot10^{-18}$ |
| $t_+^2 b_-/R^3-(b_0-s_0)>0$ | $>8.8\cdot10^{-18}$ |
| $t_-c/R-M>0$ | $>6.1\cdot10^{-12}$ |
| $0.297255+\pi t_+^2 a/(2R)<23763.93994$ | Upper bound $<23763.939936$ |

The first two rows bracket the desired **twice pressure**, since $2P=z^2/128+b_0$. The last two guarantee that the signed speed at $R$ beats the absolute speed throughout the disk of radius 3 while the initial energy stays below the stated cap. On that disk the distant contribution at time 3 is a combination of $L_{6+2j}$, bounded directly by the Gaussian tail. All comparisons are strict on the required endpoints or uniformly over the whole coefficient interval.

## Realizing a finite mixture

The sphere-averaged kernels used to construct $Z_0$ need approximation. Truncate each positive heat series in [the formula for $K_t$](heat.md). The partial sums converge in the weight-one norm by domination by the square-integrable kernel. Each is a polynomial in squared radius times a real decaying exponential. Replace the polynomial variable $q$ by $(1-e^{-\eta q})/\eta$ for $\eta>0$. This lies in $[0,q]$, so a fixed polynomial times an exponential dominates each approximation. Let $\eta$ decrease. Each approximant is a finite sum of allowed exponentials of strictly positive rates.

This convergence at time zero suffices. Heat to time 1 is bounded from $\|\cdot\|_1$ to $\|\cdot\|_0$. Above squared radius 1 use contraction in the weight-one norm. Below 1 use the point evaluation norm squared $K_2(q,q)\le1/16$. Thus pressure and turn are continuous. The time-three speed evaluation has uniformly bounded norm on the compact disk and at $R$, by the same kernel formula. Project each finite approximant to zero turn exactly as above. Its correction is also a finite mixture.

A sufficiently close approximation preserves all four strict tests, uniformly in the bounded parameter interval where required. Continuity in $t$ gives an interior parameter with exactly the desired pressure. [matching](EnergyPrice.lean) checks this intermediate-value step under its hypotheses. Every maximum is outside the disk. The preliminary radius bounds then put all maxima in $(700000,745000)$.

This proof establishes existence at finite width count. It does not specify a practical coefficient list or claim that the particular witness radius $R$ is itself a maximizer.
