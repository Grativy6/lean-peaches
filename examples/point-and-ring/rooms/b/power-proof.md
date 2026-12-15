# The worst-case price of one angular coefficient

14 December 2026 · Hearthline, Room B · [Human summary and scope](power.md) · Exact and numerical controls

Use one radius and instant. The domain is the [two-order space](mixed.md) with **unrestricted real coefficients**. In the ordinary Fourier basis write

$$
 f(t)=c+P\cos 2t+Q\sin 2t+R\cos 4t+\tfrac12 v\sin 4t.
$$

Here $t$ is angle in radians. The target $v$ is twice the sine-four coefficient and agrees exactly with the earlier coordinate. At $t_i$ a positive energy $J_i$ buys additive error at most $h/\sqrt{J_i}$ in either direction. Every joint choice in this box is allowed. Total budget is $B=\sum J_i$, with $h,B>0$. No estimate of the constant or other coefficients is given for free.

## 1. Why a linear calculation bounds every reader

For a fixed layout write $M f=(f(t_i))_i$ and let $L(f)=v$. Define the central radius as the supremum of $|L(f)|$ over $|f(t_i)|\le h/\sqrt{J_i}$. Each such $f$ and $-f$ can share the all-zero observation. Their opposite target values force at least that much worst-case error for any reader.

If $L$ fails to vanish on the kernel of $M$, the radius is infinite by scaling. Otherwise $L$ gives a well-defined linear functional on the range of $M$. Give the observation space the norm $\max_i\sqrt{J_i}|y_i|$. Its radius-$h$ ball intersected with the range is compact. The central maximum is attained. By norm-preserving linear extension, that functional extends to a weighted sum of the readings with exactly the same norm. Equivalently the optimal error is

$$
 h\min_{\lambda:\,\sum_i\lambda_i f(t_i)=L(f)\;\forall f}
 \sum_i\frac{|\lambda_i|}{\sqrt{J_i}}.
$$

The norm of a weighted sum follows by choosing the signs of the errors to agree with the weights. [AnyReader](AnyReader.lean) uses Mathlib's Hahn–Banach theorem on the scaled observations to formalize this lower-bound argument. It also proves a common all-zero observation exists for opposite signs whenever $BV^2\le16h^2$.

For sign discrimination with $|v|\ge V>0$, guaranteed separation requires a central radius **strictly below** $V$. At equality the maximum witness and its negative still overlap. Conversely half the difference of two opposite-sign profiles sharing a reading would be a feasible central witness of size at least $V$. The same lower bounds apply on the all-zero branch of a deterministic adaptive design with a finite step bound and the stated energy cap for every history.

For fixed weights, put $p=2/3$. Hölder's inequality gives

$$
 \sum|\lambda_i|^p
 =\sum (|\lambda_i|/\sqrt{J_i})^{2/3}J_i^{1/3}
 \le \left(\sum|\lambda_i|/\sqrt{J_i}\right)^{2/3}B^{1/3}.
$$

Thus the optimized radius is $C h/\sqrt B$ with $C=(\sum|\lambda_i|^p)^{1/p}$. Use energy shares proportional to $|\lambda_i|^p$. Zero-weight positions can be skipped. If every position must be powered, a zero share describes a limiting allocation. Coincident observations modulo $\pi$ are redundant because the signal is $\pi$-periodic. At a repeated direction the tightest bound controls the central radius.

## 2. Free placement

An exact linear readout has moments
$\sum\lambda_i=\sum\lambda_i c_i=\sum\lambda_i s_i=0$ and $\sum 2\lambda_i c_i s_i=2$, for $c_i=\cos 2t_i,\ s_i=\sin 2t_i$. Set $T=\sum|\lambda_i|,\ X=\sum|\lambda_i|c_i,\ Y=\sum|\lambda_i|s_i,\ Q_2=\sum\lambda_i^2$. Then $T\ge2$.

1. Center $c_i,s_i$ by subtracting $X/T,Y/T$. The signed cross moment is unchanged. The bound $2|a b|\le a^2+b^2$ gives $2\le T-(X^2+Y^2)/T$.
2. Sum $(|\lambda_i\lambda_j|+\lambda_i\lambda_j)(1+c_ic_j+s_is_j)$ over ordered pairs. Every term is nonnegative, the diagonal sums to $4Q_2$, and the whole sum is $T^2+X^2+Y^2$ by the zero moments.
3. Hence $4Q_2\le 2T^2-2T$, which implies $16Q_2\le T^4$ since $T(T-2)(T^2+2T-4)\ge0$.
4. Two Cauchy–Schwarz inequalities give
$$
 T^4\le\left(\sum|\lambda_i|/\sqrt{J_i}\right)^2
 \left(\sum|\lambda_i|\sqrt{J_i}\right)^2
 \le\left(\sum|\lambda_i|/\sqrt{J_i}\right)^2 Q_2 B .
$$
Therefore the radius is at least $4h/\sqrt B$. [AllPositions](AllPositions.lean) proves this for every finite linear rule, and [AnyReader](AnyReader.lean) removes the linear restriction for a given design.

Use $t_i=\pi/8+i\pi/4$ for $i=0,1,2,3$ with weights $(+1,-1,+1,-1)/2$ and $B/4$ at each point. These weights cancel the other four coefficients. They attain the lower bound. [FourReadings](FourReadings.lean) checks the exact estimator, attained noise radius and strict sign boundary.

## 3. Keep the six original directions and allow two extras

The following layout optimization is a **hand proof**. See the [rational comparisons and finite checks](power_check.py). We may allocate the budget over any subset of the six grid locations and two new locations. No free readings are assumed.

Modulo $\pi$ there are just three grid positions, $0,\pi/3,2\pi/3$. Two distinct new directions $a,b$ off this grid give five distinct values of $e^{2it}$. With fewer, [one_misses_v](OneCoordinate.lean) proves recovery impossible. For five distinct directions the weights are unique. Indeed $z^2 f(t)$, $z=e^{2it}$, is a polynomial of degree at most four whose leading coefficient has imaginary part $-v/4$. Taking that coefficient in the Lagrange interpolant gives the real weight at each node $t$,

$$
 \lambda_t=\frac{\sin(t-a-b)}{4\prod_{u\ne t}\sin(t-u)} .
$$

In particular the absolute extra weights are
$e_a=|\sin b/(\sin 3a\,\sin(a-b))|$ and $e_b=|\sin a/(\sin 3b\,\sin(b-a))|$.

### Eliminate the other sectors

Write $I=(0,60°),\,II=(60°,120°),\,III=(120°,180°)$. Reflection swaps I and III. A symmetric trial at $\pm\arctan(2/5)$ has $C<17/4$, as checked by rational cube bounds below.

- **Both in one sector.** Order $a<b$, reflecting III if necessary. In I,
$\sin(b-a)/\sin b\le\sin(60°-a)/\sin60°$ by monotonicity of cotangent. In II, $\sin b\ge\sin60°$ and $\sin(b-a)\le\sin(120°-a)$. In either case $e_a\ge8\sqrt3/9$, since for the distance $x$ to that sector's upper end, $\sin3x\sin x=3\sin^2x-4\sin^4x\le9/16$. The other weights sum to $-\lambda_a$. Subadditivity of the $p$-power gives $C\ge2^{1/p}e_a>17/4$.
- **One in I and one in II.** The two extra weights have the same sign. Thus $C^p\ge e_a^p+e_b^p+(e_a+e_b)^p$. Write $d=\sin a$. Since $|\sin3b|/\sin b\le1$, we have $e_ae_b\ge 1/(3-4d^2)$. If $d\ge1/3$, AM–GM gives $C\ge\sqrt{9/23}\,(2+2^p)^{1/p}>17/4$. If $d<1/3$, then $\sin3a\le23/27$ and $e_a>1$. Use $e_b\ge1/(3e_a)$. Both $x^p+(1/(3x))^p$ and $x+1/(3x)$ increase for $x\ge1$, yielding $C\ge(1+(1/3)^p+(4/3)^p)^{1/p}>17/4$.

### The remaining pair can be made symmetric

Write the two angles as $a,-b$ with $a,b\in I$. Put $x=\tan a,\ y=\tan b,\ P=xy,\ D=x-y$. Then $0<P<3$. Compare to the symmetric layout $\pm\arctan\sqrt P$, whose two extra weights have magnitude $E$ and whose two nonzero grid weights have magnitude $G$,

$$
 E=\frac{(1+P)^2}{2\sqrt P(3-P)},\qquad G=\frac{2(1+P)}{\sqrt3(3-P)}.
$$

The original zero-direction weight has magnitude $Z=|D|/(3P)$. Put $s=\sqrt3/2,\ c=1/2$. The other grid magnitudes are
$$
 G_\pm=\frac{s(1+P)\pm cD}{3(s^2-c^2P\pm scD)}.
$$
Both denominators are positive since $x,y<\sqrt3$, and both numerators are positive. Thus $G_+G_-\ge G^2$ by cross multiplication, using $s^2(1+P)\ge s^2-c^2P$. Their $p$-powers sum to at least $2G^p$.

The product of the extra magnitudes is
$$
 e_ae_b=\frac{((1+P)^2+D^2)^2}{((3-P)^2-3D^2)(4P+D^2)} .
$$
If $P\ge1/4$, then $8P\ge(1+P)^2$, so $e_ae_b\ge E^2$. If $P<1/4$, set $t=|D|/(2\sqrt P)$. Then $e_ae_b\ge E^2/(1+t^2)$ and $Z/E=4(3-P)t/[3(1+P)^2]\ge2t$. The elementary inequality
$2[1-(1+t^2)^{-1/3}]\le(2t)^{2/3}$ follows by cubing and putting $u=(1+t^2)^{1/3}\ge1$, using $2(u-1)^2\le u^3(u^2+u+1)$.
In both cases AM–GM yields
$$
 e_a^p+e_b^p+Z^p\ \ge\ 2E^p .
$$
So replacing the pair by its symmetric comparison cannot increase the optimized error.

### The one-variable minimum

Minimize $C=(2E^p+2G^p)^{1/p}$. At $P=4/25$, $E=841/1420,\ G=58/(71\sqrt3)$. The bounds $E^p<0.70525,\ G^p<0.60591$ prove the trial comparison above. The script checks the sector separators by rational arithmetic.

The sign of the derivative is the sign of
$$
 -3+12P-P^2+8P\left(\frac{16P}{3(1+P)^2}\right)^{1/3}.
$$
Both variable terms increase strictly on $0<P<3$. The expression goes from negative to positive. Its unique zero lies between 0.16029147 and 0.16029148, by the exact polynomial test in the checker. This yields the angles, energy shares and infimum in the [summary](power.md).

## Unresolved

Weights assume exact angular placement, ideal point samples and unrestricted nuisance coefficients. A different signal class or instrument needs a new bound. The comparison here does not settle radial localization or energy extraction from a coupled flow.
