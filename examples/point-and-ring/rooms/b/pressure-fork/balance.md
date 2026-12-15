# Why the fifth number can force the whole field

[Human example](README.md) · [Other side of the threshold](escape.md) · [Verification](MAP.md)

## The log

Work with $q=r^2$, density one, viscosity $1/2$ and the [original signed mixtures](../../../total/Coaxial.lean)
$$
 F(t,q)=\sum_i c_iG_{a_i}(t,q),\qquad
 G_a(t,q)=\frac{e^{-q/(a+2t)}}{(a+2t)^2},\quad a>0.
$$
Velocity is $(-y,x)F$, with pressure zero at infinity. Let $B=G_2$, $H=F-B$. Define
$$
 D_s(F)=\tfrac12\int_0^\infty F(s,q)^2dq,\qquad
 I_{ab}(F)=\int_a^b F(t,0)\,dt,\qquad
 C_s=2(1+s)^2,\qquad m_s=1+2s .
$$
These are the center pressure deficit, signed unwrapped center turn, a weight and a matched endpoint. Write $\Delta D_s=D_s(F)-D_s(B)$, $\Delta I_{ab}=I_{ab}(F)-I_{ab}(B)$. In particular $\Delta D_s$ and $D_s(H)$ have different meanings.

The [cross-term identity](../pressure/argument.md) gives
$$
 C_s D_s(H)+\Delta I_{s,m_s}=C_s\Delta D_s.
$$
For any $T\ge0$, write $M=m_T$. Adding the identities at 0 and 1 and subtracting the one at $T$ gives
$$
 \Phi(H):=2D_0(H)+8D_1(H)-C_TD_T(H)
 =2\Delta D_0+8\Delta D_1-C_T\Delta D_T+
 \Delta I_{3,M}-\Delta I_{0,T}.
$$
The turn terms telescope through two routes from 0 to $M$. [TwoArms.lean](TwoArms.lean) checks the identity and its signs.

## Strictness, including the boundary

For a nonzero finite mixture $H$, the discrepancy $D_s(H)$ strictly decreases at every pair of distinct nonnegative times. In fact the angular heat equation and integration by parts give
$$
 \frac{d}{ds}D_s(H)=-H(s,0)^2-2\int_0^\infty q\,(\partial_q H(s,q))^2dq.
$$
The Gaussian terms have sufficient decay. [StrictPressure.lean](StrictPressure.lean) derives the same rate by differentiating the rational pairings. If two values tie, Rolle’s theorem gives an intermediate zero derivative. Both nonpositive terms vanish. The spatial derivative vanishes on every positive squared radius by continuity, and the value at zero vanishes. Thus the entire slice is zero. [Zero-slice propagation](../../../total/AlignedAxis.lean) gives the same conclusion for the history.

For $T\ge1$ any nonzero $H$ therefore satisfies
$$
 \Phi(H)>(10-C_T)D_T(H).
$$
The first discrepancy alone supplies strictness. If
$$
 D_0(F)\le D_0(B),\quad D_1(F)\le D_1(B),\quad D_T(F)\ge D_T(B),
 \quad I_{0,T}(F)\ge I_{0,T}(B),\quad I_{3,M}(F)\le I_{3,M}(B),
$$
the right side of the balance identity is nonpositive. At $1\le T\le\sqrt5-1$, $C_T\le10$, so $H=0$. The conclusion needs only the displayed five directions. In particular, **the late pressure matters as a lower bound**. Earlier pressure upper bounds on their own do not supply it.

For $1<T<3$, even keeping the two turns exactly, the [older directed-cycle test](../withdrawals/graph.md) using only pressure upper bounds has no pressure return here. Contracting the turn equalities leaves three vertices $\{0,T\},\{1\},\{3,M\}$. Pressure edges go from the first to the second, the second to the third, and directly from first to third. Every arrow goes forward. The identity above uses information that graph discarded.

## Five widths and noisy readings

At $1\le T\le9/8$ we have $10-C_T\ge31/32$. Since $T\le3$, contraction also gives
$$
 (10-C_T)D_3(H)\le\Phi(H).
$$
Allow each true value to miss its inequality by at most $10^{-6}$ times the reference value. The reference has
$D_s(B)=1/[4(2+2s)^3]$ and $I_{ab}(B)=(b-a)/[(2+2a)(2+2b)]$.
The five error coefficients on the right therefore sum to
$$
 2D_0(B)+8D_1(B)+C_TD_T(B)+I_{0,T}(B)+I_{3,M}(B)
 =3/32+\frac{5T}{16(1+T)}\le141/544.
$$
Hence $D_3(H)<2.8\cdot10^{-7}$. With a cap of five starting widths for $F$, the difference uses at most six. [The translation estimate](../pressure-rank/bound.md) gives
$$
 qH(3,q)^2 \le 12D_3(H)<.0985^2/(1024e).
$$
This deviation is below .0985 of the reference peak speed. The [coordinator's exterior bound](../../../total/PressureAllowance.lean) puts every reference speed outside the band below .803 of its peak. Radius 2 thus beats every exterior point, including the endpoints, in the candidate. [ForkBalance.lean](ForkBalance.lean) proves this directly from the mixture, count and actual-time bounds using separate upper estimates on the five terms.

This covers unknown $T$ in the stated interval if the same $T$ governs all three moving endpoints and the allowances hold relative to the corresponding actual reference. Arbitrary independent timestamp errors or a fixed set of raw numbers would be different contracts.

## What changes on longer chains

For a chain $t_j=2^j-1$, $0\le j\le k$, use the first $k$ pressure times and a further pressure at $t_{k-1}<T<t_k$. Replace the two turn intervals by $[0,T]$ and $[t_k,1+2T]$. The first weights sum to $2\sum_{j=0}^{k-1}4^j$. The same comparison forces the reference exactly through
$$
 T_*=\sqrt{(4^k-1)/3}-1 .
$$
For $k\ge2$ this lies in the specified interval. The [construction past the switch](escape.md) works for each finite $k$. These conclusions for all $k$ are hand arguments. The Lean proofs above address the two-link case.
