# Keep six and add up to three

[Example](README.md) · [Free placement](free.md) · [Map](MAP.md)

Use the two promises and prices in [the example](README.md). Nominal old angles are the multiples of 60° in the stated frame. A purchased reference bounds the **common** residual angle. It does not buy a new set of nominal positions. All formulas use radians. This is a hand proof with the [rational tangent check](price.py). The [proof inventory](MAP.md) identifies the Lean parts.

## Why only diameters remain

For an even part invariant under a half-turn, $f(t)+f(t+\pi)$ determines its value twice. An odd part reverses sign. On **up to six distinct lines through the center** the odd part can take arbitrary specified values at one chosen end of each line. For six representatives $t_i$ distinct modulo $\pi$ use the cardinal functions
$$
  g_i(t)=\prod_{j\ne i}\frac{\sin(t-t_j)}{\sin(t_i-t_j)}.
$$
A product of five first harmonics contains only orders 1, 3, 5. The functions take the identity matrix of values. For fewer lines add dummy lines first. A common offset leaves the allowed odd space invariant.

With six original marks and at most three more, there are at most six lines. A singleton gives no information about the even part. On each complete diameter the only constraint is its average, with error radius half the sum of the two radii. Indeed point residuals with the same prescribed sum can be distributed between the two error intervals exactly when the average bound holds. Fit the remaining opposite differences and singleton values by the odd interpolation above. Such profiles are allowed because the odd coefficients are free. At coinciding positions the smallest error interval controls a centered collision, so additional spending there cannot improve this lower bound.

Without a new diameter, the old even readings can all be zero while the fourth sine has either sign. Use $\pm(\sin 4t+\sin 2t)/2$ and fit the singletons. [Unpaired](Unpaired.lean) gives an explicit alternative formula for three singletons. For an equilateral triangle starting at $a$, the especially small correction is
$$
 \sin3t(\cos t-\cos(2t-3a))=
 \tfrac12(\sin4t+\sin2t-\sin(5t-3a)-\sin(t+3a)).
$$
This vanishes on all nine. Thus a third singleton can be useless while one added diameter changes the answer.

## Four averages leave a single contrast

Put the new diameter at $x$ modulo $\pi$. Reflection allows $0<x\le\pi/2$, exchanging the two old side pairs and reversing the sign question. Write $y_s$ for the average on the line at $s$. Define
$$
 l_s(x)=\frac{1+2\cos(2(x-s))}{3},\quad s=0,\ \pi/3,\ -\pi/3.
$$
With frame error $\delta$, [the exact contrast](Diameter.lean) is
$$
 D=y_x-\sum_s l_s(x)y_s
  =\sin(3x)\,[v\cos(x+4\delta)-u\sin(x+4\delta)].
$$
The three old averages of the constant and second harmonic are free coordinates. Their matrix is invertible since these are three equally spaced phases in the doubled angle. So fixing $u,v,\delta$ places **only** this one constraint on four averages.

Write $d\le\pi/36$ for the dial bound. If $x+4d\ge\pi/4$, the interval $[x,x+4d]$ meets $[\pi/4,\pi/2]$. At an angle $\phi$ in the overlap take $v=1,u=\cot\phi$ to make the contrast zero. Negate both coefficients for the other sign. Both fit the zero data. Otherwise $0<x<\pi/4$, and the least signed contrast in either direction is
$$
 G=\sin(3x)m,\qquad m=\cos(x+4d)-\sin(x+4d)>0.
$$
Indeed $|x+4\delta|\le x+4d$ with equality at $\delta=d$, and the extremal positive case uses $u=v=1$.

Let $w_i$ be the eight point weights, $1/2$ on each new point and $-l_s/2$ at each old point. With $j_i>0$, the exact condition is
$$
 G>\sum_i |w_i|/\sqrt{j_i}.
$$
The contrast gives sufficiency. If the error sum is at least $G$, choose eight ideal values proportional to $\operatorname{sign}(w_i)/\sqrt{j_i}$, scaled down to give contrast $G$. Match their averages by the free three coordinates, then their differences by the odd wave, prescribing zero also at the ninth point if present. Each reading can be reported as zero. Negation gives the conflicting sign. The argument covers all decoders. Missing observations can be modeled by granting an arbitrarily small extra budget before taking a lower bound.

## All spending splits and angles

Hölder gives the infimum wave bill $(\sum |w_i|^{2/3})^3/G^2$, with relative spending $|w_i|^{2/3}$ as in [the earlier power proof](../power-proof.md). Since $|l_s|=\sin(3x)/(3|\sin(x-s)|)$, this is
$$
 W=\frac{2C^3}{m^2},\qquad
 C=\sum_{i=1}^4 (k_i\sin b_i)^{-2/3},\quad
 k=(1,3,3,3),\quad b=(3x,x,\pi/3-x,\pi/3+x).
$$
Keep the prior $d=\pi/36$ and pay $W$, or buy $0<d\le\pi/36$ and pay $F=W+0.01/d^2$. Paying for a weaker bound never helps.

Each term of $C$ is log-convex in $x$ since $-\log\sin$ is convex on $(0,\pi)$. Addition preserves log-convexity by Hölder. Also $m=\sqrt2\sin(\pi/4-x-4d)$, so $W$ and $F$ are convex on the live triangle cut by the prior. Thus a tangent at one trial point is a **global** lower bound. With $c_i=(k_i\sin b_i)^{-2/3}$, $q=\cos(x+4d)+\sin(x+4d)$,
$$
 W_x=2W\left(q/m-\frac{\sum_i c_i b_i'\cot b_i}{C}\right),\qquad
 F_d=8Wq/m-0.02/d^3.
$$
Every possible coordinate change is less than one radian. Subtracting absolute derivative bounds from the trial value therefore suffices. For the prior use just $W_x$. The [checker](price.py) encloses these operations with rational trigonometric remainders, integer cube roots and outward rounding. It needs no assumption that a numerical search found the optimum.

| Choice | Trial angle | Dial residual | Enclosure of infimum |
|---|---:|---:|---:|
| Prior | 10.306762° | 5° | $1110.35680837 < B_* <1110.35680838$ |
| Paid | 15.401534° | 0.992913° | $263.72888005 < B_* <263.72888006$ |

The positive design in [EightPaid](EightPaid.lean) uses exactly 15°, with a certified one-degree bound. It already succeeds at 263.99. If a ninth point must also be powered, 0.01 remains at budget 264. A's stop test is covered by the six original readings at this spend, because each error is strictly below $1/3$. Thus 264 also settles the joint whole-unit cost for the fixed six. Numerical values and hashes

## Unresolved

The argument that extra singleton readings can be fit uses unrestricted odd coefficients. An upper bound on the fifth wave can change that step. The triangle example needs only amplitude $1/2$.
