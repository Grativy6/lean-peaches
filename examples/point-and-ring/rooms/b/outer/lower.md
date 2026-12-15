# Why one observation rules out all the wrong radii

[Example](README.md) · [Global upper bound](upper.md) · [Checks and sources](MAP.md)

## Normalize the earlier energy

Keep the energy at time 1 as side information. In [Room B’s moment coordinates](../aperture/moments.md) at base time 1 with $d=4$, put
$$
 x_i=\frac{a_i-2}{a_i+6},\qquad X_n=\sum_i C_i(1-x_i)^2x_i^n,\qquad
 \|X\|^2=\sum_{n\ge0}(n+1)X_n^2=\frac{E_1(F)}{\pi/128}.
$$
The reference is $X=(1,0,\ldots)$. Work’s [mixtures](../../../total/Coaxial.lean) have $a_i>0$ and allow arbitrary real coefficients. Denote the positive-radius signed tangential speed by $v_F(c,r)=rF(c,r^2)$.

One probe at time $c>1$ and radius $r$ measures $v_F$ with error at most $h/\sqrt j$. Divide its true value by $v_0=r\exp(-r^2/(2+2c))/(2+2c)^2$, the reference value. The ratio is a linear functional $L(X)$. We identify functionals and their representing vectors in this weighted real Hilbert space. Write
$$
 p=\frac{3-c}{1+c},\quad k=\frac{2r^2}{(1+c)^2},\quad z=\frac{r^2}{4(c-1)},\qquad
 P(y)=\sum_{j\ge0}\frac{y^j}{j!(j+1)!}.
$$
Then
$$
 N=\|L\|^2=\frac{P(z^2)e^{-2pz}}{(1-p^2)^2}.
$$
Indeed, the [earlier price formula](../aperture/moments.md) with $q=r^2$ gives the reciprocal squared cosine with the reference. Since $L(e_0)=1$, this equals $N$. The test on a single power vector $(x^n)$ is $(1+px)^{-2}\exp(kx/(1+px))$ by substitution. It determines the coefficients of $L$.

At time 3, write $w=R^2/8$ for the radius being tested. Up to a common positive factor, the signed speed functional is
$$
 A_w(X)=\sqrt w\, e^{-w}\sum X_n w^n/n!.
$$
The sign of its radial derivative is the sign of $G_w(X)=\sum (1+2n-2w)X_n w^n/n!$. Define the following inner products.
$$
\begin{aligned}
 K(b,w)&=\langle A_b,A_w\rangle=\sqrt{bw}\,e^{-b-w} P(bw),\\
 U(w)&=\langle L,A_w\rangle=\sqrt w\,e^{-(1+p)w}P(kw),\\
 S(w)&=\|G_w\|^2=(1-4w+8w^2)P(w^2)-8w^3P'(w^2),\\
 C(w)&=\langle L,G_w\rangle=e^{-pw}([1-2(1+p)w]P(kw)+2kwP'(kw)).
\end{aligned}
$$
The derivation by series products in [the radius argument](../aperture/radius.md) works at general $r$ with the displayed $k,z$.

## Project away a proposed violation

Suppose a competing record has $L(X)>0$ and $N-L(X)^2/\|X\|^2<\gamma$. For any comparison $Q$ with
$$
 \langle L,Q\rangle>0,\qquad
 \langle L,Q\rangle^2>\gamma\|Q\|^2,
$$
one must have $Q(X)>0$. Otherwise subtract the positive multiple $\langle L,Q\rangle Q/\|Q\|^2$ from $L$. The resulting functional has squared norm below $N-\gamma$ and a value at least $L(X)$. This contradicts Cauchy–Schwarz. [Support](Support.lean) checks this implication.

Here are the two instrument settings. Collect work at radius 2. Let $J=J(7/4)$ be the [integral to the reading time](../../shared/ChargeClock.lean).

| Time | Probe radius | Charge | $h$ | Maximum normalized energy | $\gamma$ |
|---:|---:|---:|---:|---:|---:|
| 7/4 | 7/4 | 1/32 | 0.00075 | 1.01 | 0.47 |
| 7/4 | 1.9291 | $J$ | 0.0009341 | 1 | 0.53348 |

For the first, $J>1/32$ and a report $y\ge0.0289$ gives $L(X)\ge(y-h/\sqrt j)/v_0>0.7437$. Here $N<1.0174$, so $N-L(X)^2/1.01<0.47$. Even the lowest reference report exceeds the cutoff. [OuterGate](OuterGate.lean) checks the physical charge, the reference reading, these report implications and the conditional projection step. The norm estimate and comparisons are checked by intervals below.

For the second, any report shared with the reference forces $L(X)\ge1-2h/(v_0\sqrt J)>0.7015692$. The factor two allows separate errors in both worlds. The interval check gives $N-L(X)^2<0.53348$. Reducing $h$ to 0.00075 leaves the same error if we spend $J(0.00075/0.0009341)^2$, about 0.02404053.

## Cover the continuum

A nonzero finite Gaussian sum has a positive maximum of absolute speed at some finite positive radius, since it decays to zero at infinity and vanishes at the origin. The positive meter bound and uniqueness of finite exponential sums exclude the identically zero time-three profile. In detail, group equal widths and remove the slowest-decaying exponential at infinity successively. Zero at time 3 would force all grouped coefficients to vanish.

- **Inner and near outer.** On $0\le w\le1/8$ and $9/8\le w\le81/50$, the checker proves $C(w)^2>\gamma S(w)$. Take $Q=G_w$ or its negative to make the inner product positive. The derivative cannot vanish, so a nonzero maximum is impossible there.
- **Farther out.** For $81/50\le w\le16$ and each sign $\sigma$, use $Q=A_b-\sigma A_w$. Here $b$ is the squared comparison radius divided by 8. For the positive sign use radius 2.625 until $w=25/8$, then 2. For the negative sign use 1.6046 throughout. The signs may use different comparison radii. The checker proves
$$
 U(b)-\sigma U(w)>0,\quad
 (U(b)-\sigma U(w))^2>\gamma(K(b,b)+K(w,w)-2\sigma K(b,w)).
$$
Thus some interior signed speed beats the absolute value at the outer point. These are hypothetical values in the same candidate flow. No further measurements are purchased.

- **Infinite tail.** Use $b=1/2$, corresponding to radius 2. With $p_n=e^{-w}w^n/n!$, $K(w,w)=\sum p_np_{n+1}\le\max p_n$. For $w\ge16$ this maximum is at most $p_{16}(16)<0.1$. For indices below 16 use monotonic decrease in $w$ and comparison at 16. For higher indices $p_n(n)$ decreases, since $(1+1/n)^n<e$. Also $P(x)\le e^{2\sqrt x}$ by retaining diagonal terms in the product of two exponential series. Thus
$$
 U(w)\le\sqrt w\,e^{-1.45w+2\sqrt w},\qquad K(b,w)\le\sqrt{bw}\,e^{-(\sqrt w-\sqrt b)^2}.
$$
Both bounds decrease beyond 16. With their values there, the same comparison holds simultaneously for both signs.

[lower.py](lower.py) bisects the finite intervals until each inequality is verified on the entire interval. For tight amplitude comparisons it uses the first derivative on the whole interval to bound the departure from its midpoint. [arith.py](arith.py) encloses rational operations, roots, exponential series and $P,P'$ by directed integer arithmetic. No assumption about the location or number of competing maxima enters these tests. [Output](../../EVIDENCE.md)
