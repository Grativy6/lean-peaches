# Any finite list of exact charge readings

[Example](example.md) · [Infinite readings](infinite.md) · [Contraction in Lean](Correction.lean)

## Statement

Take any prescribed bounded measurable tangential drag $-\gamma(t,r)u$, with $0\le\gamma\le H$ supported in a fixed disk through time 3. Choose finitely many times through 3 and read the exact cumulative mechanical work on one battery. Assume the loaded reference $B(q)=e^{-q/2}/4$ has every fastest radius strictly between 1 and 3 at time 3. Then a finite signed mixture matches every reading exactly and has its fastest radii outside radius 3. Both trials can have the same positive gain.

After discarding empty intervals, let $m$ be the number of successive intervals of positive load measure. For $m>0$ the challenger needs at most $m+1$ widths. Its initial angular profile may be positive and strictly decreasing. There is no initial energy bound. This proof is for one accumulated work channel. Separate simultaneous sensors are a different question.

## 1. Each later interval supplies an independent direction

Let $U_t$ be the linear evolution under this fixed load, $S_t$ free heat in the four auxiliary dimensions. For nonnegative $f$,
$e^{-3H}S_t f\le U_t f\le S_t f$
through 3. See the [model](example.md) and the [comparison argument](../charge-record/reach.md). Start the first interval at zero. Work with increments instead of cumulative levels. In interval $i$ write
$$
 d\mu_i=\pi q\gamma(t,\sqrt q)\,dq\,dt,\quad
 Q_i(f)=\int(U_t f)^2\,d\mu_i,\qquad
 L_i(f)=2\int U_t B\,U_t f\,d\mu_i .
$$
A zero reference increment means zero load measure because $U_t B>0$. That interval is redundant for all flows.

Consider the linear functionals $L_i$ on the span of $f_j(q)=e^{-jq/2}/4$ for integers $j\ge1$. They are independent. To see this, use the nonnegative finite combinations
$$
 D_n(q)=B(q)(1-e^{-q/2})^n .
$$
For any earlier retained interval $i$ and later one $j$, we show $L_i(D_n)/L_j(D_n)\to0$.

Let $T$ be the endpoint of interval $i$, so $T>0$. Some part of $j$ with positive load measure has times at least $S>T$. Let $R$ contain the brake. Write $y$ for an initial point in four dimensions and $x$ for a contact point with $|x|\le R$. The free heat density is $k_t(x,y)=(2\pi t)^{-2}e^{-|y-x|^2/(2t)}$. At large $|y|$, uniformly over contacts,
$$
 \begin{aligned}
 k_t(x,y)&\le (2\pi T)^{-2}e^{-(|y|-R)^2/(2T)}
 &&(0<t\le T),\\
 k_t(x,y)&\ge (6\pi)^{-2}e^{-(|y|+R)^2/(2S)}
 &&(S\le t\le3).
 \end{aligned}
$$
The first bound follows by increasing $t$ to $T$ after replacing distance by $|y|-R\ge2\sqrt T$. The ratio of the two bounds tends to zero because $S>T$.

Split $D_n$ into the parts inside and outside $|y|=Y$. For any $\epsilon>0$ choose $Y$ so large that the outer contribution to $L_i$ is at most $\epsilon L_j(D_n)$ for all $n$. Indeed the last two bounds apply under the positive integrals. Their fixed multipliers are at most $2\int U_tB\,d\mu_i$ above and at least $2e^{-3H}\int_{t\ge S}U_tB\,d\mu_j>0$ below.

Inside $Y$ the numerator contribution is at most $C(1-e^{-Y^2/2})^n$, using heat contraction in the supremum norm. Restricting the denominator to $Y+1\le |y|\le Y+2,\ t\ge S$ gives a lower bound $c_Y(1-e^{-(Y+1)^2/2})^n$ with $c_Y>0$. Thus the inner ratio vanishes. Let $\epsilon$ tend to zero. For a linear relation among the $L_i$, divide its value on $D_n$ by the value of the last functional having nonzero coefficient. This forces that coefficient to vanish, a contradiction.

## 2. Correct all the work increments at once

The columns $L(f_j)$ therefore span $\mathbb R^m$. Since $L(f_1)=2Q(B)\ne0$, choose $m$ basis columns including $f_1=B$. Let $P$ invert the resulting matrix into this finite span, so $L(Px)=x$. Use the maximum norm on the reading vector. The single broad Gaussian
$$
 G_M(q)=\frac{C}{M}e^{-q/M^2},\qquad C=e^{3H+1},
$$
has width $M^2$. On the observation region its loaded angular magnitude is at most $C/M$. Put $\|f\|_*=\max_i \sqrt{Q_i(f)}$ and $t=\|G_M\|_*$, which tends to zero since each load measure is finite. Pick $k\ge1$ bounding $2\|B\|_*$ and the operator norm of $P$ into this seminorm.

The vector of actual increments from $B+G_M+Px$ minus $Q(B)$ is
$$
 x+E(x),\qquad E(x)=L(G_M)+Q(G_M+Px).
$$
Cauchy on each interval gives
$$
 \|E(0)\|\le kt+t^2,\qquad
 \|E(x)-E(y)\|\le k(2t+k\|x\|+k\|y\|)\|x-y\|.
$$
For $r=2t(k+t)$ and $M$ large, $2k(t+kr)\le1/2$. Then $x\mapsto-E(x)$ sends the closed radius-$r$ ball into itself and contracts distances by at least a factor of two. Its fixed point gives **exact** equality of all increments. This is the step formalized in [Correction.lean](Correction.lean). The smallness needed depends on the chosen measurement times. No uniform bound on a sufficient $M$ is asserted.

## 3. The correction leaves the wrong peak in place

The correction coefficients tend to zero. Each chosen $f_j/B\le1$ and $|f_j'|/|B'|\le j$. Thus for large $M$, $B+Px$ is positive, strictly decreasing and bounded above by $2B$, even before adding the positive decreasing $G_M$.

At time 3 the speed at radius $M$ is at least
$$
 e^{-3H}C(1+6/M^2)^{-2}\exp[-1/(1+6/M^2)]\longrightarrow1 .
$$
Through radius 3 speed is at most $3(2/64+C/M)$, with limit below .1. All maxima lie outside. Widths in $P$ are at most 2 and already include the reference, so there are at most $m+1$ terms. When no interval has any load the readings all vanish. Use just a sufficiently broad positive Gaussian, whose free peak beats the inner disk by an arbitrarily large factor even after the fixed attenuation $e^{-3H}$.

A deterministic protocol that chooses the next time and the intervening bounded compact load only from previous readings has the same obstruction if it stops on the reference after finitely many reports. Freeze that path and its prescribed remaining schedule. The matching challenger follows it by induction. Continuous feedback, extra measurements or an independent energy cap would change the premises.
