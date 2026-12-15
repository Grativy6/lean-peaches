# Matching the exact initial energy

[Try the levels](try.html) · [Inside guarantee](lower.md) · [Outside example](upper.md)

## Why an upper bound and an exact value can still leave the same question

Hold the true readings at $P=(1+10^{-6})/256$ and $T=(1-10^{-6})/16$, with the [fixed observation times](README.md). The residual allowance $b_0=2(P-T^2)$ is positive. Write any compatible finite flow as
$$
 F_0=zB_0+V_0,\qquad T(V)=0,\qquad\|V_1\|_0^2=b_0,
$$
using the [time and norm conventions](heat.md) with $z=1-10^{-6}$ and $B$ the earlier exact solution.

Suppose a strict comparison between the speed at a particular radius and the maximum on a fixed compact disk has been proved for this flow. **We can increase its initial energy to any prescribed larger finite level while keeping that comparison and both readings.**

Take a pulse $J_a$ with initial width $a>0$ and strength $2a$. Its initial energy is $\pi/2$ for every $a$. Its initial energy cross term with any fixed finite mixture tends to zero as $a\downarrow0$, by the [exact pairing](../../../total/MixedEnergy.lean). Its time-one unweighted norm and its uniform speed at time 3 both tend to zero, by the single-term formula.

Let $K_0=16B_0$, so $K_1=K$ has turn 1. Put $W_a=J_a-T(J_a)K_0$. Its turn is zero. The subtracted coefficient tends to zero, preserving those limits. For $0\le t\le L$, use the starting profile
$$
 F_{a,t,0}=zB_0+
 \frac{\sqrt{b_0}}{\|V_1+t W_{a,1}\|_0}
 (V_0+t W_{a,0}).
$$
For fixed $L$ the denominator tends uniformly to $\sqrt{b_0}>0$. The turn and pressure are now exact for every parameter. Time-three speeds converge uniformly to those of the original flow. The initial energies converge uniformly to $E(F)+t^2\pi/2$ by the cross-term limit and the normalization.

Choose $L$ large enough to pass the requested energy, then $a$ small enough to preserve the comparison and that strict upper endpoint. At $t=0$ the original energy is unchanged. Apply continuity in $t$. The [Lean step](EnergyPrice.lean) is called exact_energy. The construction uses at most the old widths, the two fixed reference widths and one extra narrow width. It depends on the absence of a common positive lower bound on all starting widths.

Apply this to the [outside example](upper.md), which beats the disk at $R=730736.731$. Every level at or above 23,763.93994 admits an outside example with these same readings. Through 23,764 the [preliminary exclusions](lower.md) place all its maxima between 700,000 and 745,000. The argument does not claim that whole radius window at arbitrarily large energies.

## An explicit three-width inside example

Start at time 1 from
$$
 z B_1+\sqrt{b_0xy/2}\,(E_x/x-E_y/y).
$$
It has the prescribed readings by [orthogonality](../fixed-clock/escape.md). The initial energy lies between 0.296635319741 and 0.296635319742.

Use the same correction with $a=10^{-9}$. The time-one pulse has coefficient $2a/(a+2)^2$ on $E_{1+a/2}$, and subtracting its turn projection can only reduce its norm. The [level check](level.py) bounds $124\|W_{a,1}\|_0<\sqrt{b_0}$, so the formula is continuous on the entire interval from 0 through 124. Its energy exceeds 24,134 at the end. It uses only three starting widths. The [earlier one-ppm guarantee](../fixed-clock/rounded.md) therefore keeps all fastest radii inside the band throughout.

Every energy on the displayed scale is attained. For 23,763.94 specifically, the two test points bracket a solution between 123.0433271601 and 123.0433271640. No monotonicity in $t$ is required.

## A CLEAN PEACHES distinction

At energy 23,763.94 a receiver can know all three exact values and still have two compatible histories with opposite answers. A separately justified upper bound of 23,763.93 is stronger for this question because it excludes the outside history. The receiver cannot infer that stronger premise from extra digits of the same three values. The positive residual $b_0$ is essential. At the nominal pressure and turn with zero error the two readings already determine the entire flow.
