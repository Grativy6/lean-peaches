# Three lengths price every scale in one family

[Reader](index.html) · [What this can rule out](ARGUMENT.md) · [Source map](MAP.md)

## 1. Data and contract

Fix an allowance $k\ge3$. Call the first positive row x and the later positive row y. Write $u=\lfloor\log_2 x\rfloor$ and $v=\lfloor\log_2 y\rfloor$. Suppose $2^a\mid y-x$. Put

$$c=k(\lfloor\log_2 k\rfloor+2),\quad C=2\lfloor\log_2 k\rfloor+5,\quad W=u+3.$$

The later row must supply at least $(e+1)v-c$ powers of two in the cleared polynomial value, for an integer $e\ge2$. Every hit supplies this for $e=k-1$. We also need k distinct roots of the polynomial in a characteristic-zero domain. A sufficiently late hit supplies this by the earlier prime argument. For a power-of-two allowance we can build the roots directly.

The exact budget question below is about a stated family of **estimates**. The numbers a and u may be varied before we know whether any row supplies them.

## 2. Pay for the polynomial

Let m be the number of imposed orders, d the degree bound and L the number of starting bits per coefficient. Define $j=2(d+1)-km$, the excess of the input dimension over the number of scalar conditions. Require $m>0$.

As in the previous weighted reduction proof, two coefficient lists can be made to collide whenever

$$km\big(C(d+1)+2\big)<jL.$$

Their difference supplies a nonzero pair A,B of degree at most d and coefficient bound $2^{L+1}$. For each $i<m$, the polynomial $A_i(X)+XB_i(X)$ is divisible by the cleared count. The subscripts denote Hasse derivatives.

From the earlier Wronskian argument we get a nonzero integer $J=(A+yB)_i(x)$ at some $i\le j+k-1$. Indeed $2d<k(m-1)+(j+k-1)$ by one, and the budgets below imply $d<(k-1)m$. Its magnitude is at most $2^{dW+L+v+2}$. Taylor expansion at y gives the two divisibility bounds $(e+1)v-c$ and $a(m-i)$. Thus, writing $T=dW+L+3$, the two bills are

$$ T+c\le ev,\qquad T+v+a(j+k-1)\le am.$$

These and the dimension condition define [Fits](Budget.lean). They ensure J is divisible by a power of two strictly larger than its own magnitude, an impossibility. [Exclusion](Exclusion.lean) performs this comparison without requiring a hit at x.

## 3. An exact necessity

Put

$$P(p,q)=(kq+p)(pW+Ckq).$$

The slope inequality is

$$ (e+1)P(p,q)+2eap^2<2eapq. $$

Every feasible choice gives this inequality at $(p,q)=(j,m)$. The dimension condition gives $P(j,m)<2j(T+W)$. The two bills imply $j+k-1<m$ and $a\ge W$. Since $e\ge2$ and $k\ge3$, we have $(e+1)W\le ea(k-1)$. This absorbs the extra W when combining the two bills. [Necessity](Necessity.lean) includes all the integer offsets.

Write $R=2ea$, $A_0=(e+1)W+R$, $B_0=\max(0,R-(e+1)k(W+C))$, $C_0=(e+1)Ck^2$. Expansion gives

$$ A_0p^2+C_0q^2 < B_0pq.$$

Completing the square shows this can hold only if $B_0^2>4A_0C_0$. Conversely this strict test works with the **integer** slopes $p=B_0,\ q=2A_0$. No real approximation is needed.

## 4. A sufficient cutoff

For any slopes passing the strict inequality, take

$$m=2qpt,\quad j=2p^2t,\quad d=p(kq+p)t-1,\quad
L=kq(C(kq+p)t+2)+1.$$

Then $T\le Pt+E$ with $P=P(p,q)$ and $E=2kq+4$. Set

$$M=2ap(q-p)-P,\quad D=eM-P,\quad Z=E+a(k-1).$$

The strict inequality gives $M,D>0$. For

$$ v\ge 1+\left\lfloor\frac{P(Z+M)+M(E+c)}D\right\rfloor,\qquad
t=1+\left\lfloor\frac{v+Z}M\right\rfloor,$$

all three estimates hold. This bound can be very large. It is sufficient and depends on the chosen slopes. [WholeTail](WholeTail.lean) checks the construction. Consequently the ability to pay at **some** later scale is equivalent to being able to pay at **every sufficiently large** later scale. This equivalence is about feasibility of the estimates. It makes no existence claim for x or y.

## 5. The triangle

Set

$$X=(e+1)k(W+Ck),\qquad Y=(e+1)kC(k+1).$$

Completing the square again, keeping the positive sign, converts the strict test into

$$\sqrt X+\sqrt Y<\sqrt{2ea}.$$

The [minimum number of shared bits](Lengths.lean) is exactly

$$1+\left\lfloor\frac{X+Y+\lfloor\sqrt{4XY}\rfloor}{2e}\right\rfloor.$$

For $k=16,e=15,u=43{,}105$ we have $X=14^2Y$. At $a=424{,}320$ the available length is $15\sqrt Y$ and the two required lengths meet exactly. No scale passes. Increasing a to 424,321 works for every sufficiently large scale. [Equality](Equality.lean) gives this example and a family of exact ties.

## 6. Rates

If the earlier agreement is $a=qu$ for a fixed integer q, the comparison eventually works for all sufficiently large u precisely when

$$ 2eq>(e+1)k.$$

Equality cannot pay the constant terms. In [Rate](Rate.lean), a positive difference makes the squared linear term dominate the other side, and scaling up preserves a success. With a later hit, $e=k-1$, the condition for integer q is $2q>k+1$. When the later row supplies the same rate, $e=q-1$, it is $2q>k+2$.

At sixteen, $9u$ shared bits pay against a true hit starting at $u=311{,}380$. They never pay against the same rate. With $10u$ the respective first lengths are 34,952 and 63,488. The proofs of these crossovers are in [Threshold](Threshold.lean).

## Unresolved

The sharp prices concern the specified coefficient budget, derivative order and magnitude estimates. A different nonvanishing argument or an independently supplied short polynomial could change the price.
