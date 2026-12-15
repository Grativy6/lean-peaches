# A price for any finite array

[Human comparison](README.md) · [Retain the six](argument.md) · [Proof inventory](MAP.md)

In the [unit experiment](README.md) the sharp threshold for a freely chosen array to serve **both** questions is
$$
 \boxed{\frac{512}{9}+\frac{0.01}{d_*^2}},\qquad
 d_*=\tfrac18\arcsin(7/16).
$$
It is between 60.0101873995 and 60.0101873996. Success requires strictly more. The [60.019 witness](EightFree.lean) is checked in Lean. Below is the hand proof of sharpness, with [exact rational enclosures](free_price.py).

## Why a cheap eighth probe can spoil the sign

Here is a useful bound for every positive integer $n$. Consider a real profile with arbitrary lower frequencies $0,\ldots,n-1$ and term $v\sin(nt)/2$. At nominal angles $t_i$ pay $j_i>0$ for independent error bounds $1/\sqrt{j_i}$. Let $P_{2n}$ denote the product of the **largest $2n$** charges. Any exact linear reader $\sum w_i y_i=v$ on this space obeys
$$
 T=\sum_i |w_i|/\sqrt{j_i}\ \ge\ 2 P_{2n}^{-1/(4n)}.
$$
At least $2n$ nonzero weights are necessary. Equal charges on the $2n$ successive extrema of the sine attain the bound with alternating weights $1/n,-1/n,\ldots$.

**Proof.** Set $z_i=e^{it_i},\ a_i=(1,z_i,\ldots,z_i^{n-1})^\top$ and $\mu_k=\sum_i w_i z_i^k$. Then $\mu_k=0$ for $|k|<n$ and $\operatorname{Im}\mu_n=2$. Define
$$
 D=\sum_i w_i z_i^n a_i a_i^*,\qquad H=\sum_i |w_i|a_i a_i^*.
$$
The $(r,s)$ entry of $D$ is $\mu_{n+r-s}$, so it is triangular with determinant $\mu_n^n$. For any scalars $c_i$, Cauchy–Binet expands
$$
 \det\big(\sum_i c_i a_i a_i^*\big)
 =\sum_{|S|=n}|\det[a_i]_{i\in S}|^2\prod_{i\in S} c_i.
$$
Taking absolute values gives $\det H\ge|\mu_n|^n$. Meanwhile $\sum_i w_i a_i a_i^*=0$, so the positive and negative contributions to $H$ are each $H/2$. Both have full rank.

Use either sign group. Write $P_\pm$ for the product of its $n$ largest charges and $T_\pm$ for its contribution to $T$. Replacing $|w_i|$ by $|w_i|/\sqrt{j_i}$ multiplies every term in its nonnegative determinant expansion by at least $1/\sqrt{P_\pm}$. Every diagonal entry of the new positive semidefinite matrix is $T_\pm$. Hadamard's determinant inequality gives
$$
 T_\pm^n\ge\frac{\det H}{2^n\sqrt{P_\pm}}.
$$
Add the two root bounds and apply arithmetic–geometric mean, using $P_+P_-\le P_{2n}$. This gives $T\ge|\mu_n|P_{2n}^{-1/(4n)}$, as claimed.

## Why this controls any decoder

On the finite-dimensional space above, maximize $|v|$ subject to $|f(t_i)|\le1/\sqrt{j_i}$. If a zero-sample profile has nonzero target, scaling already defeats the reader. Otherwise $v$ factors through the sample image. Its norm in the weighted maximum norm is attained on the compact unit ball of that image. A norm-preserving linear extension to all records has norm $T$. This is the same finite-dimensional argument as in [the earlier sign calculation](../power-proof.md). Therefore the bound gives an actual pair of opposite target values that can share a report, even for a nonlinear decoder.

Now take $n=4$. Let $R\ge0$ pay for alignment and put $d=\min(\pi/36,0.1/\sqrt R)$, with $d=\pi/36$ if $R=0$. Write $M=\cos(4d)-\sin(4d)>0$. The true coefficient pairs $(u,v)=(1,\pm1)$ with common offsets in their respective worlds $\delta=\pm d$ have the **same** apparent cosine coefficient and apparent sine coordinates $\pm M$. All rotated lower harmonics remain free, and the fifth can be zero. If $2P_8^{-1/16}\ge M$, scale the centered witness to this size, add the common cosine component and obtain one record compatible with both signs. Thus
$$
 \boxed{M^2 P_8^{1/8}>4}.
$$
The geometric mean of the top eight charges must exceed $4/M^2$. In particular the total probe bill $B$ must exceed $32/M^2$.

Eight regular readings at $22.5°+45°j$ with equal charges $B/8$ attain this strict test. Their alternating sum divided by four reads the apparent fourth sine coordinate with error at most $2/\sqrt{B/8}$. Everything changing sign under a half-turn cancels. Hence the sign-only threshold is $32/M^2$ with a given bound, about 89.58256 at ±5°. If paying, minimize $32/M^2+0.01/d^2$. This is convex by the same log-convexity argument as [for fixed probes](argument.md). A supporting tangent gives the enclosure 52.383767830 to 52.383767832 for the paid optimum.

## Combine the two contracts

Test the very same readings for [A's stop guarantee](../../a/derivation.md), under its own hypotheses. A probe contributes a nonempty guaranteed arc exactly when its charge exceeds 4. Let $k$ count these useful probes and $S$ be their total charge. Their open arcs must cover the circle, so $k>2$ and
$$
 S>L_k=\frac{4k^3}{(k-2)^2}.
$$
This follows by applying Jensen to the sum of the arc lengths $(1-2/\sqrt j)/2$. See [A's mean bound](../../a/Power.lean).

**At least eight useful probes.** Then $L_k\ge L_8=512/9$, since $L_k$ increases after six. Consequently $B>\max(512/9,32/M^2)$. For $d\le d_*$ the reference alone costs at least $0.01/d_*^2$. For $d>d_*$, the paid sign price increases strictly with $d$. Indeed its derivative is
$$
 \frac{256(\cos(4d)+\sin(4d))}{M^3}-\frac{0.02}{d^3}>0
$$
since $d_*>0.05$ and $M\le1$. Keeping the free prior already needs more than 89 for the sign. Taking $d=d_*$ makes the two probe thresholds equal because $M^2=1-\sin(8d)=9/16$. An arbitrarily small surplus with the eight regular probes gives both strict guarantees. A common shift preserves the cover.

**Fewer than eight useful probes.** Suppose the entire spend is at most $C=60.011$, slightly higher than the claimed threshold. Three or four useful probes already exceed it. For $k=5,6,7$, the top eight charges include every useful one. Ordinary arithmetic–geometric mean on the two groups gives
$$
 P_8 \le (S/k)^k\,((C-R-S)/(8-k))^{8-k}
 \le (L_k/k)^k\,((C-R-L_k)/(8-k))^{8-k}.
$$
The product decreases past its unconstrained maximum $S=k(C-R)/8<L_k$. Any case with $C-R\le L_k$ is already impossible.

For every $R$ we have $M^2\le a+bR$, $a=0.43,\ b=0.05$. On the paid branch $f(R)=1-\sin(0.8/\sqrt R)$ is concave. With $y=0.8/\sqrt R\le2\pi/9<\pi/4$, one has $Rf''/f'=-(3-y\tan y)/2<0$. Its tangent at $R=4$ has intercept below 0.43 and slope below 0.05. The retained-prior value is below 0.43 as well.

Raising $M^2 P_8^{1/8}/4$ to the eighth power now leaves only $(a+bR)^8(C-L_k-R)^{8-k}$ times a constant. The maximum is at
$$
 R=\frac{8(C-L_k)-(8-k)a/b}{16-k}.
$$
Exact arithmetic bounds the original ratio strictly below 0.571, 0.835 and 0.975 for $k=5,6,7$ respectively. Every case contradicts the sign requirement of a ratio above one. In particular seven useful readings plus any number of cheap readings cannot beat the regular eight.

## Unresolved

The joint price uses two separately quantified promises on signed angular profiles. A weaker sign class with the first and third harmonics forbidden has fewer moment constraints. This determinant argument does not impose the same lower price there.
