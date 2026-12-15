# How to match all five readings and still escape

[Setup](balance.md) · [Small exact example](example.md) · [Checks](MAP.md)

This is a hand proof for ordinary finite signed Gaussian mixtures. No common cap on their widths, strengths or energy is imposed. Fix $1<T<3$, $M=1+2T$. All three pressure readings and both signed turns must match the reference exactly. Write $H=F-B$ and $\|H\|=\sqrt{D_0(H)}$. Equal profiles count as one field, so this is a norm. For each $s\ge0$, $\sqrt{D_s}\le\|\cdot\|$ by [pressure contraction](../../../total/WidthDecay.lean).

## Move the endpoint values

For a signed mixture $J=\sum c_iG_{a_i}$ put $A_t(J)=\sum c_i/[2(a_i+2t)]$. Then $I_{ab}(J)=A_a(J)-A_b(J)$. At any fixed finite set of distinct times, arbitrary primitive values can be imposed by a fixed linear interpolation operator. Indeed, choose as many distinct positive widths as there are times, bring the resulting rational function to a common denominator, interpolate the numerator and take partial fractions. See [the explicit construction](../withdrawals/graph.md).

Call a perturbation *neutral* when all its primitive values agree at $0,1,3,T,M$. It need not be zero. For $z=(z_0,z_1)$ choose a linear correction $Jz$ whose primitive values relative to time zero are
$$
 \begin{array}{c|ccccc}
 t&0&1&3&T&M\\ \hline
 A_t(Jz)-A_0(Jz)&0&z_0&z_0+z_1&0&z_0+z_1.
 \end{array}
$$
Write $J_0,J_1$ for its two columns. Starting from a small neutral $G$, solve
$$
 H=G+J_0\,2D_0(H)+J_1\,8D_1(H).
$$
The endpoint differences then give $\Delta I_{0,1}=-2D_0(H)$ and $\Delta I_{1,3}=-8D_1(H)$. By [the balance identity](balance.md) this matches pressure exactly at 0 and 1. The connector turns also match exactly. The last pressure matches precisely when
$$
 \Phi(H)=2D_0(H)+8D_1(H)-C_TD_T(H)=0 .
$$

## The correction is small and continuous

Put $K=2\|J_0\|+8\|J_1\|$. On $\|H\|\le r$ the correction has norm at most $Kr^2$ and Lipschitz constant at most $2Kr$, since
$$
 |D_s(H)-D_s(V)|\le(\|H\|+\|V\|)\|H-V\|.
$$
If $\|G\|\le r-Kr^2$ and $2Kr<1$, iteration is a contraction on that ball in the finite span of $G,J_0,J_1$. Its fixed point $\Psi(G)$ is an actual finite mixture. For two inputs, subtract the equations to get a Lipschitz constant $1/(1-2Kr)$ for the solution map. In particular $\Psi(\lambda G)=\lambda G+O(\lambda^2)$ for each fixed neutral $G$ near zero.

## Get the two signs when $C_T>10$

The unit field $U_a=2a^{3/2}G_a$ has
$$
 D_s(U_a)=(a/(a+2s))^3,\qquad
 A_s(U_a)-A_0(U_a)=-2s\sqrt a/(a+2s).
$$
The latter tends to zero for both $a\downarrow0$ and $a\to\infty$. Interpolate away those primitive differences at the five knots. The correction tends to zero in norm and leaves a neutral field $N_a$.

The balance $\Phi(N_a)$ tends to 2 as $a\downarrow0$ and to $10-C_T$ as $a\to\infty$. Choose two **finite** widths with opposite signs. A sufficiently small common scaling keeps the segment between those two neutral fields inside the input ball and preserves the two signs after applying $\Psi$. The nonzero quadratic terms are of order $\lambda^2$, while the correction changes them by $O(\lambda^3)$.

## A large speed that costs little pressure

Fix any disk $r\le R$. A neutral field of arbitrarily small norm can still have an arbitrarily large positive time-three speed outside the disk. Here are the details of the [distant construction](../withdrawals/graph.md) with all endpoint corrections retained.

1. Use $f_n(y)=[4\cdot2^{-y}(1-2^{-y})]^n$. Then $f_n(1)=1$ while $\int f_n^2\to0$ by domination by $16\cdot2^{-2y}$. Write it as the finite sum $\sum b_i e^{-\mu_i y}$ with positive rates.
2. Prescribe initial angular speed $W(0,q)=(A/L)f_n(q/L^2)$. The corresponding starting widths are $L^2/\mu_i$ and the strengths $A b_i(L^2/\mu_i)^2/L$. The squared norm is $A^2\int f_n^2/2$. For fixed $A,n$, speed at time 3 and radius $L$ tends to $A$, and on the disk the speed tends uniformly to zero. This follows by replacing each starting width by its value plus 6 in the Gaussian formula.
3. Every primitive difference at a fixed pair of endpoints is $O(1/L)$ for fixed $A,n$, because the central angular factor is uniformly $O(1/L)$ on bounded time intervals. Only differences need correction. Use the same finite interpolation to make the field neutral. This changes its norm by $O(1/L)$ and its speed uniformly by $O(1/L)$ since the correcting widths are fixed.

Choose the amplitude first, then $n$ large for the small norm, then $L$ large for the local errors. Add the **same** small neutral field to the entire input segment above. When the norm is sufficiently small the corrected endpoint signs persist by continuity. All other components, including the corrections produced by $\Psi$, have uniformly bounded speeds on the whole plane. They use a fixed finite basis and uniformly bounded coefficients, independently of $A,n,L$. Thus the amplitude can be chosen large enough to beat the entire disk even after correction.

The intermediate value theorem now gives an input with $\Phi(\Psi(G))=0$. Every required reading matches **exactly**. The remote advantage persists through this last step. Gaussian decay and continuity give a maximum, and all maximizing radii are beyond the chosen disk. [ForkBalance.lean](ForkBalance.lean) checks the final scalar implication assuming a continuous path meeting the other four readings. Construction of the path is the preceding hand argument.

For the [longer chain](balance.md#what-changes-on-longer-chains) use one correction variable per early pressure, cumulative primitive increments along the chain and matching connector values at the other endpoints. Replace $K$ by $\sum C_{t_j}\|J_j\|$. The two limiting signs are now $2$ and $\sum C_{t_j}-C_T$. The proof is otherwise unchanged.

## Any one missing record

For the five times in this experiment the undirected links are $0\!-\!1,\ 1\!-\!3,\ T\!-\!M,\ 0\!-\!T,\ 3\!-\!M$. They form a single simple cycle, regardless of which way the directed pressure implications point. Remove any one and the remaining graph is a tree.

More generally, if the retained pressure and exact turn links make an undirected forest, give every pressure edge the desired primitive increment $C_sD_s(H)$ in its forward direction and every measured turn edge increment zero. There is no compatibility condition left. Assign primitive values by summing along the unique paths from chosen roots and interpolate. The same contraction with sufficiently small neutral input now preserves **all** remaining pressures and turns exactly, with no scalar root to find.

Use the neutral distant field alone as the input. Every surviving reading is exact and all fastest radii can escape. The omitted reading can even remain within any positive **two-sided** error allowance. The corrected input tends to zero in pressure norm and its primitive differences at every original knot are small. This explains why all five slips matter in the uncapped exact experiment.

## The old chain with exact pressures

The [earlier withdrawal experiment](../withdrawals/labels.md) kept pressure upper limits on a chain and **lower** turn bounds over selected intervals. Its criterion still holds if every surviving pressure must match exactly. A fully retained interval suffices as before. If none survives, each measured interval crosses a missing pressure link. Give successive connected pressure blocks strictly decreasing primitive levels in time order. Interpolate and scale by a small positive $\lambda$. This makes each measured lower turn bound strictly slack, with equal primitive values across every retained pressure link. Use the forest correction for the pressure links alone. Its order-$\lambda^2$ effect preserves the strict turn margins. A further sufficiently small neutral distant addition gives the same escape.

Therefore the Catalan count in that experiment survives the upgrade to exact pressures **with those lower turn bounds**. Arbitrary graphs of exact turns and exact pressures can impose several simultaneous balance conditions. This proof does not decide all of them.
