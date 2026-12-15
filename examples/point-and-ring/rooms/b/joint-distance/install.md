# A finite width budget for the closest interval

[Overview](README.md) · [Original comparison](../remote-radius/witness.md) · [Numerical bounds](install.py) · [Checks](../../EVIDENCE.md)

We show that **25,000 widths suffice** to place every fastest radius between 15,367.466 and 15,367.467 with the original ten-ppm allowances. This construction is existential. It first uses polynomial factors and then returns to actual distinct positive starting widths by finite differences.

## 1. Keep what the two readings already constrain

Use the notation of [the distance proof](../remote-radius/distance.md). Write
$$
 R=15367.4666,\quad C=15367.467,\quad D=L_R-L_2+(1-a_R)b.
$$
The [existing comparison](../remote-radius/witness.md) uses $Y_*=\theta(b+\beta D)$, with $D\perp b$, $0<\beta<.00003001,\ \theta=.99999+10^{-15}$. Its turn and pressure have strict slack. Write $w_s=\langle L_s,Y_*\rangle/\theta$. Then $w_R-|w_s|>5\cdot10^{-10}$ on $1\le s\le3$.

Use a finite-dimensional subspace $S$ containing $b$, with orthogonal projection $P$. Put $E=(1-P)D$ and $Y=\theta(b+\beta P D)$. This preserves the turn and can only reduce the squared norm. Denote the new speed with sign divided by $\theta$ in the same peak units by $v_s=w_s-\beta\langle E,L_s\rangle$. We will have
$$
 \|E\|<.0026,\qquad \|(1-P)L_s\|<10^{-30}\quad(1\le s\le3).
$$
Then $\langle E,L_R\rangle=\|E\|^2+\langle E,L_2\rangle$. The loss against a nearby point is at most $\beta(\|E\|^2+2\|E\|10^{-30})$, below $2.029\cdot10^{-10}$. The quadratic cost is crucial. [Lean projection identity](Projection.lean)

## 2. Two sets of basis functions

Use the [ordinary Laguerre polynomials](../width-gap/witness.md), with orthonormal functions
$\psi_j(t)=\sqrt{2\mu}\,e^{-\mu t}L_j^{\rm pol}(2\mu t)$ for $j\ge0$.
Here the superscript distinguishes the polynomials from the speed vectors $L_s$. They are complete in $L^2(dt)$. Indeed a vector orthogonal to the family has every derivative of its Laplace transform zero at $\mu>0$. Analytic continuation and the polynomial density argument of [the earlier witness](../remote-radius/witness.md) force it to vanish.

Let $S$ be the **sum** of the following two spans in the original $y$ coordinate.

| Purpose | Variable | Rate $\mu$ | Degrees |
|---|---|---:|---|
| Remote | $t=y/R^2$, with the unitary change of scale | $n=24960$ | $0,\ldots,n-1$ |
| Center | $t=y$ | $1/4$ | $0,\ldots,39$ |

The second span contains $b$. The first uses effective rate $n/R^2$ in $y$. Each effective rate is strictly between zero and $1/2$.

### Center terms

For the heat density $k_s(y)$ use the generating function of its coefficients $\int k_s\psi_j$. Summing the polynomial definition gives
$\sum_{j\ge0}L_j^{\rm pol}(x)u^j=(1-u)^{-1}\exp[-xu/(1-u)]$.
Using the Gaussian transform at rate $1/4$ gives
$$
 \frac{\sqrt{1/2}}4(1-u)\exp[-s^2(1+u)/8].
$$
In this and the next coefficient computation one may integrate for small $|u|$ by exponential domination and then identify Taylor coefficients. For $s\le3$, multiply by $\sqrt{8e}s$ to represent the speed vector. The absolute sum from $j=40$ onward is bounded by $6(9/8)^{39}/(39!(1-(9/8)/40))<10^{-30}$.

### Remote terms

In the scaled variable, $L_R$ becomes $\sqrt{8e}$ times the density of $T=|R e_1+Z|^2/R^2$ from [the finite calculation](finite.md). Let $c_j=\mathbb E\psi_j(T)$ with $\mu=n$. Define
$$
 a=4n/R^2,\quad \tau=(1-a)/(1+a),\quad x=2n/(1-a^2),\quad
 \ell_j=e^{-x/2}L_j^{\rm pol}(x).
$$
The Gaussian transform gives
$$
 \sum c_j u^j=\frac{\sqrt{2n}}{(1+a)^2}
 \frac{1-u}{(1-\tau u)^2}
 \exp\!\left[-\frac{n}{1+a}-\frac{x\tau u}{1-\tau u}\right].
$$
With $\ell_{-1}=0$, the coefficients satisfy
$$
 c_j=\frac{\sqrt{2n}\exp(na/(1-a^2))}{(1+a)^2}\tau^j
 \left[\ell_j+\frac{1-\tau}{\tau}\frac jx(\ell_j-\ell_{j-1})\right].
$$
Indeed multiply the ordinary polynomial generating function by $(1-u)/(1-\tau u)$. The sum of the preceding $j$ polynomials is $j(L_{j-1}^{\rm pol}-L_j^{\rm pol})/x$, from the recurrence.

To control all omitted degrees set
$$
 E_j=j^2(\ell_j-\ell_{j-1})^2+xj\ell_j\ell_{j-1}
     =x\sum_{i<j}\ell_i^2.
$$
By the [contour bound](../width-gap/contour.md) at $m=n,\ B=25200$, $E_n<.33n$. This applies to polynomial times exponential functions by the [finite-difference approximation](../width-gap/witness.md) at fixed degree.

Completing a square gives $E_j\ge x(j-x/4)\max(\ell_j^2,\ell_{j-1}^2)$. Since $x\le4j(j+1)/(2j+1)$ for $j\ge n$, we have $E_{j+1}/(j+1)^2\le E_j/j^2$. The right-hand threshold increases and it is enough to check $j=n$. See [the checked recurrence](Laguerre.lean). Thus for $j\ge n$
$$
 \max(\ell_j^2,\ell_{j-1}^2)\le
 \frac{.33j}{nx(1-x/(4n))}<\frac{.34}{n}\frac jn.
$$
Put $c=(1-\tau)n/(\tau x)$. The squared bracket in the coefficient bound is at most $(.34/n)(1+2c)^2(j/n)^3$. Sum using $(j/n)^3\le e^{3(j-n)/n}$ and $\tau\le e^{-2a}$.
$$
 8e\sum_{j\ge n}c_j^2\le
 \frac{8e\cdot.68\,(1+2c)^2}{(1+a)^4}
 \frac{\exp(2na/(1-a^2)-4na)}{1-\tau^2 e^{3/n}}.
$$
The square root is below .002537. Adding the center error proves $\|E\|<.0026$. These are separate approximation bounds for two basis spans. The actual orthogonal projection is onto their sum.

## 3. Keep the remote maximum inside the interval

The inner band is already covered. The [exclusion](../remote-radius/distance.md) applies directly to the final finite mixtures. We still have to cover **all** $s\ge C$ under projection.

Write $h=s-R$, so $h\ge.0004$. Put $\kappa=e\sqrt{2/\pi}$. The [off-diagonal upper estimate](../remote-radius/witness.md) is $\kappa R$ times the exponential of
$$
 h/(2R)-h^2/8+h^2/(4R^2)+15/R^4 .
$$

- **For $.0004\le h\le1$** this exponent is below $-.0000174h$ by dividing by $h$ and using the smallest $h$. Hence $K(s,R)\le\kappa R(1-.0000173h)$. The lower diagonal estimate gives $K(R,R)\ge\kappa R(1-.0000053h)$. The old advantage $w_R-|w_s|$ exceeds $.99\cdot.000012h-4\cdot10^{-18}$, since $\beta\kappa R>.99$.

  For the change of direction, use the lower off-diagonal estimate $K(s,R)\ge\kappa\sqrt{sR}\,e^{-h^2/8}(1-1/(2sR)-12/(sR)^2)$, dropping the nonnegative extra term from the angular integral. The diagonal upper bounds are at most $\kappa s,\kappa R$. With $1-e^{-h^2/8}\le h^2/8$ and $(\sqrt s-\sqrt R)^2\le h^2/(4R)$ this yields
$$
 \|L_s-L_R\|^2 \le \kappa\left[\frac{h^2}{4R}+\frac{(R+1)h^2}{4}+\frac{1.01}R\right]<100^2 h^2 .
$$
  Projection costs at most $2\beta|\langle E,L_R\rangle|+100\beta\|E\|h$ in this absolute comparison. More than $2\cdot10^{-10}$ remains.
- **For $R+1\le s\le2R$** the exponent decreases from below $-.124$. Thus $|v_s|<.89$ by $K(s,R)<.884\kappa R,\ \beta\kappa R<1.001,\ \|L_s\|<259$ and the negligible central tail. At $R$, $v_R>.98$.
- **For $s\ge2R$** the projected time-one vector $Y$ has norm below $10^{-7}$ on $y\ge2R^2$. Indeed the difference from $Y_*$ has norm at most $\theta\beta\|E\|<8\cdot10^{-8}$. For each of $L_R,L_2$ the tail requires a Gaussian displacement exceeding $.4R$. Use $\mathbb E e^{|Z|^2/8}=4,\ k_s\le1/4$ and the exponential formula for $b$ to bound the rest. The part of $s k_s$ on $y\le.75s^2$ requires a displacement greater than $.1s$ and has norm at most $s e^{-s^2/1600}$. On $y>.75s^2$ apply the [shift inequality](../pressure-rank/bound.md) at $y-2R^2\ge s^2/4$ to the translate of $Y$. Its span is translation invariant of dimension at most 25,000. Thus $s|Y(y)|\le2\sqrt{25000}\cdot10^{-7}$. The two pieces give $|v_s|<.001$ after restoring $\sqrt{8e}$ and dividing by $\theta$.

## 4. Actual starting data

The new vector has strict slack in the pressure and turn inequalities. All comparisons outside the previously excluded region have a uniform positive gap. In each of its two polynomial factors replace $y$ by $(1-e^{-\eta y})/\eta$. The resulting functions converge in $L^2((1+y)dy)$ by polynomial domination. For small enough $\eta>0$ the two groups contain at most $24960+40$ distinct exponential rates, all strictly between zero and $1/2$. Each gives an allowed positive starting width. The [uniform transfer estimate](../remote-radius/witness.md) preserves the strict gaps and both readings. The count-free exclusion covers the remaining exterior radii for the resulting mixtures.

The auxiliary projection and the approximation use different operations. No claim about rounding the physical coefficients is made.
