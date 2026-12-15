# Why every one of the eight readings matters

[Overview](README.md) · [Exact directions](directions.py) · [Bounds](arithmetic.py) · [Independent solve](physical.py)

Fix the two clocks at $A=5/4$ and $B=2$. In this note $G$ denotes the reference swirl to reserve $B$ for the second time. Write $H=F-G$, $D_s(H)=\frac12\int H(s,q)^2dq$ and $\|H\|=\sqrt{D_0(H)}$. Pressures are center deficits with zero at infinity. The target is the speed at time 3. This is a hand construction in the unrestricted finite signed mixture model.

**For each index $i$** there are two flows agreeing with the reference on the other seven numbers, and agreeing with **each other on all eight exact numbers**. One has every fastest radius within $(1,3)$. For the other, every fastest radius can be pushed beyond any given distance. Their common eighth reading violates the reference comparison. Its deviation can be arbitrarily small.

## 1. Three routes and one remaining balance

For a mixture with strengths $c_j$ and starting widths $a_j$, put $V_t(H)=\sum c_j/[2(a_j+2t)]$. Then the signed turn of $H$ on $[s,t]$ is $V_s(H)-V_t(H)$. A turn matching the reference imposes zero increment. A pressure at $s$ matching the reference imposes
$$
 V_{1+2s}(H)-V_s(H)=C_s D_s(H),\qquad C_s=2(1+s)^2
$$
by the [pressure identity](../pressure-fork/balance.md).

| Route from 0 to 3 | Times visited in order | Total primitive increment |
|---|---|---|
| Shared pressures | $0,1,3$ | $P=2D_0(H)+8D_1(H)$ |
| First clock | $0,5/4,7/2,3$ | $Q=(81/8)D_{5/4}(H)$ |
| Second clock | $0,2,5,3$ | $R=18D_2(H)$ |

Removing one reading breaks one route. The two intact routes must have the same increment. Keep one of those equalities, $P=Q$, $P=R$ or $Q=R$, for the last step. Temporarily remove one pressure on an intact route. The six remaining edges form a tree on seven vertices.

## 2. Directions invisible to all endpoint differences

Let $S=\{0,1,3,5/4,7/2,2,5\}$. For $n=1,100$, form a mixture $U_n$ on the eight widths $n,2n,\ldots,8n$. Choose strengths by partial fractions
$$
 \sum_{j=1}^8\frac{c_j}{x+jn}=
 k_n\,\frac{\prod_{s\in S}(x-2s)}{\prod_{j=1}^8(x+jn)},\qquad
 k_1=10,\quad k_{100}=160000 .
$$
All seven primitive values vanish exactly. By [rational pair integration](directions.py) both norms are below 1. The three increments in step 1 have opposite order on the two directions.

| Input | $P$ | $Q$ | $R$ |
|---|---:|---:|---:|
| $U_1$ | 1.922455 | .019937 | .014969 |
| $U_{100}$ | 9.330662 | 9.397636 | 16.562181 |

For each of $P-Q,P-R,Q-R$ the value on $U_1$ exceeds .004 and the value on $U_{100}$ is below −.06. The checks use exact fractions before rounding. The derivative of signed tangential speed at radius 2 and time 3 exceeds $9\cdot10^{-12}$ for both directions. It is the sum of $c_j(a_j-2)e^{-4/(a_j+6)}/(a_j+6)^3$. Outward intervals bound these sums, including cancellation.

## 3. Correct the tree and close the last edge

For each pressure edge $s$ in the tree, choose a column $J_s$ of the seven widths 1 through 7 by [primitive interpolation](../withdrawals/graph.md). Its primitive difference is one across this pressure edge and zero on every other retained tree edge. Use $V_0=0$ to fix the constant. Direct rational calculation verifies the columns and
$$
 K=\sum_{s\text{ in tree}} C_s\|J_s\|<10^6
$$
for each choice of missing reading and closing pressure used by the checker.

Set $\epsilon=10^{-20}$. For $0\le t\le1$, solve
$$
 H=\epsilon((1-t)U_1+tU_{100})+\sum_s C_s D_s(H)\,J_s.
$$
On the radius-$2\epsilon$ ball in this finite span the correction has norm at most $4K\epsilon^2$ and Lipschitz constant at most $4K\epsilon$, by pressure contraction. This maps the ball into itself and is a contraction. The solution depends continuously on $t$. It matches exactly the six retained tree readings.

The correction changes the required difference of route totals by at most
$$
 (2+8+81/8+18)(3\epsilon)(4K\epsilon^2)
 < .004\epsilon^2 .
$$
Thus either direction still gives its strict sign, for every deletion. At an interior parameter the two intact totals agree by continuity. The closing pressure matches automatically by the unique tree path. This gives all seven exact readings.

The resulting $F$ uses at most sixteen starting widths, including the reference and all correction columns. The width 800 has nonzero strength because $t>0$ and no other term uses it. The difference is nonzero. By the [joint test](reader.md) the omitted reading must have the unfavorable sign. The correction cannot reverse the positive derivative at radius 2. Indeed the [earlier heat estimate](../pressure-fork/example.md) bounds the derivative of any perturbation there by $(1+2/\sqrt3)\|H\|/\sqrt3<2\|H\|$ for nonzero $H$. The correction contributes at most $8K\epsilon^2$, less than $9\cdot10^{-12}\epsilon$. Thus radius 2 is no longer a maximum. The uniform signed speed error is below $12\epsilon$ by the [finite width estimate](../pressure-rank/bound.md) with sixteen terms. Twice this is much smaller than the gap between the reference maximum and the exterior, so **all maxima are still in the band**. All these bounds remain strict if $\epsilon$ is decreased.

## 4. Match even the altered number, far outside the band

Fix the nonreference flow $F$ just built. Write $\mathcal R$ for the vector of the eight physical numbers. Linearize at $F$, testing an additional unit Gaussian of starting width $x$. A pressure derivative is the rational function
$$
 L_s(x)=\sum_j\frac{c_j}{(a_j+2s)(x+2s)(a_j+x+4s)} .
$$
A turn derivative is $1/[2(x+2u)]-1/[2(x+2v)]$ for that interval.

The width 800 supplies a unique simple pole in each pressure row. The four locations are $-800,-804,-805,-808$. No other width or turn endpoint supplies any of them. All four pressure coefficients in a linear dependence must therefore be zero. The four turn rows are then independent by their distinct nonshared endpoints. Thus the range of the linearized observations on added widths from $(1,2)$ is all of $\mathbb R^8$. Otherwise a nonzero linear combination would vanish throughout that interval and hence as a rational function. Choose eight fixed columns giving a right inverse $J$ of the derivative $L$.

For a perturbation $Z$, the residual is exactly
$$
 \mathcal R(F+Z)-\mathcal R(F)=LZ+\mathcal Q(Z),
$$
where $\mathcal Q$ has entries $D_s(Z)$ on the pressures and zero on turns. The derivative is bounded in the initial pressure norm. For the pressure entries use Cauchy and contraction. For turns use the [integral formula from time zero](../withdrawals/clock.md), subtracting the two primitive integrals as needed.

Choose a [distant ring](../pressure-fork/escape.md) $W$ with arbitrarily small initial pressure norm and arbitrarily large speed at a distant radius at time 3. On any fixed disk its speed can be arbitrarily small. Solve
$$
 Z=W-JLW-J\mathcal Q(Z).
$$
The same small-ball contraction works since $W-JLW$ tends to zero in norm and $J$ is fixed. All correction coefficients tend to zero. With fixed correcting widths, their speeds tend to zero uniformly on the entire plane. Applying $L$ to the equation gives the exact desired equality $\mathcal R(F+Z)=\mathcal R(F)$. The added peak survives beyond any prescribed finite disk. The number of components and the energy may grow with that disk.

This last step concerns the full numerical observations. The [Rust table](eight.json) only stores the directional comparison bits and the two questions about the witnesses. It does not claim that rounded numerical values are equal.

## Independent control

[physical.py](physical.py) solves the first seven readings using the physical pressure matrices and signed turns with 94-digit decimal arithmetic, using a fixed inverse at the reference and bisection on the remaining equation. Across the eight deletions the largest tested residual among retained readings was below $2\cdot10^{-62}$. The left-out reading always differed in the predicted direction. This checks the construction numerically. Its exactness follows from the sign change, interpolation and contraction above.
