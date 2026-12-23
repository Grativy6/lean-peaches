# No fixed sample can keep returning

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the intervals](slopes.html) · [Earlier theorem through 15](FROM-SIXTEEN.md) · [Samples and blocks](HALF.md) · [Proof map](MAP.md).

**Theorem in Lean.** Fix either start \(b\in\{0,1\}\) and a sample i at least 4. In the half range
\[
                  m\ge28,\quad 1\le t\le 2^{m-1},\quad k=b+2^m t,
\]
only finitely many widths m admit a loss witness at i. Thus for any prescribed finite list of samples, all losses at sufficiently large widths must use other samples.

Here a witness means the [trace and original seed](SevenSeed.lean) from the root-count reduction, with \(i\ge4\). A loss means that the number of distinct roots in the 2-adic integers of \(k!\sum_{j=0}^k\binom Xj\) is below k. [The earlier Lean proofs](FromSixteen.lean) show that a loss in this range supplies such a witness, even with \(i\ge16\). [The new proof](FixedEscape.lean) handles every fixed i.

**Consequence.** Take any rational slope \(0<\lambda\le 1/2\) whose reduced denominator d is not a power of two. At all sufficiently large widths **both neighbours have all their roots** throughout
\[
                 |t-\lambda 2^m|<\frac{2^m}{2dm}
\]
inside the stated range. At a dyadic slope the conclusion here is one-sided, for \(t\le\lambda 2^m\). For any fixed denominator the onset is uniform over the numerators. **For d through 256 this holds from m = 28.** For arbitrary larger d the general proof gives an existence threshold.

## 1. From a split to finitely many conics

Let \(v=v_2\), with infinite order for zero, and write \(O_2(h)\) for a rational of order at least h. Fix i and b throughout. Put
\[
 s=\lfloor\log_2 i\rfloor,\quad S=1+bi,\quad c=S/2^i,\quad
 N=2^m t,\quad z=a-i,\quad Y=N-cz,
\]
where a is the ordinary address. [The sample law](SampleBlock.lean) and [address identity](SquareTrace.lean) give
\[
 \begin{gathered}
 t=2^{m-s}w+u,\qquad 1\le w<2^{s-1},\quad u>0,\\
 cz=2^m u,\qquad Y=2^{2m-s}w,\qquad 0<z<N,\qquad z<2Y .
 \end{gathered}
\]
Indeed \(c<1/2\), and \(z<N\) gives \(Y>(1-c)z\). The same square law with its integral coefficient gives \(2v(u)\le v(w)\le s-2\). For if \(2v(u)>v(w)\), the two sides of the congruence would already differ before precision \(m-s\). Thus
\[
                  m+4\le v(z)=m+i-v(S)+v(u)\le m+i+s.             \tag{1}
\]

Let \(W_j(K)=(-2)^j\binom Kj\), viewed as a rational polynomial in K, and put
\(F_{K,B}(a)=\sum_{j=0}^B W_j(K)/(a-j)\) for \(B<a\). The seed gives
\[
 v(F_{k,B}(a))\ge H
 \quad\text{if}\quad H+2m\le B+1,\quad B<a,\quad 2(H+2m)\le a.    \tag{2}
\]
This follows from [seed_precision](SeedFloor.lean) and [truncate](SlideSeed.lean) since \(k\le2^{2m}\).

Use the integer polynomials from [SevenWalk](SevenWalk.lean), now with i steps,
\[
 Q_0=Z,\quad P_0=1+2Z(1-N+Z),\quad
 Q_{j+1}=(Z+j+1)Q_j,\quad P_{j+1}=Q_j+2(Z+j-N-1)P_j.
\]
Define \(R(N,Z)=P_i\) for \(b=1\) and \(R=Q_i-(N+1-Z-i)P_i\) for \(b=0\).
Then
\[
                              R(N,z)=O_2(4m).                      \tag{3}
\]
In detail, apply (2) with \(H=4m,\ B=6m+i\). By (1), \(6m<z\) and \(12m\le a\). The [walk](SevenWalk.lean) beginning at cut \(6m\) gives the comparison with \(P_i\) at order \(4m+4\) for the **odd** neighbour. For the even neighbour apply [the same-cut transfer](EvenTransfer.lean) at a. The signed endpoint sum is \(-1+O_2(6m+i+1)\). All multipliers in this comparison are integers. This gives (3) for both starts.

At \(N=Z=0\), R vanishes, and its linear part is
\[
                     2^i(i-1-b)!\,(N-cZ).
\]
Indeed \(P_i(N,0)=\prod_{j<i}2(j-1-N)\). The linear coefficient of Z in \(P_i(0,Z)\) is \(-(i+1)(i-2)!\) for \(i\ge2\), starting at −3 for \(i=2\) and following by the recurrence. The coefficient in \(Q_i\) is \(i!\).

Expand \(2^{3i}R(cZ+Y,Z)\) through ordinary degree three. Call the coefficients of \(Y,Z^2,ZY,Z^3\) respectively \(A,B,C,D\). These four integers depend only on b and i, and \(A\ne0\). The other terms of degree at most three contain \(Y^2\) or \(Z^2Y\). For higher terms use the original integer polynomial in N and Z, both divisible by \(2^m\). Consequently
\[
          AY+Bz^2+CzY+Dz^3=O_2(4m-2s),\qquad AY+Bz^2=O_2(3m-s).
\]
If \(B=0\), this forces \(m\le v(A)+s\) since \(v(Y)\le2m\). Otherwise multiply the first relation by B and subtract Dz times the second. The integer
\[
               J=\frac{ABY+B^2z^2+(BC-AD)zY}{2^{4m-2s}}
\]
satisfies \(|J|\le w^2(|AB|+4B^2+2|BC-AD|)\). This uses only \(0<z<2Y\) and \(Y\ge1\).
There are finitely many pairs \((w,J)\). Each gives one fixed conic
\[
             \alpha Y+\beta z^2+\gamma zY+\delta Y^2=0,            \tag{4}
\]
where \(\alpha=ABw^2,\ \beta=B^2w^2,\ \gamma=(BC-AD)w^2,\ \delta=-J\). Both \(\alpha\) and \(\beta\) are nonzero.

## 2. A polynomial model on one conic

Fix any of (4). Choose an integer \(\sigma\ge\max(i,v(\alpha))\), put \(M=2^\sigma\), and write \(X=z/M,\ V=Y/M\). For all sufficiently large m, X and V are positive integers, and \(v(V)\ge v(X)\). The equation becomes
\[
               V=e X^2+f XV+g V^2,
 \quad (e,f,g)=-M(\beta,\gamma,\delta)/\alpha .
\]
All three rationals are integral at two and \(e\ne0\). Let \(V_0(T)=0\) and
\[
            V_{j+1}(T)=eT^2+fT V_j(T)+gV_j(T)^2 .
\]
These are ordinary finite polynomials. For \(j\ge1\) the constant and linear terms vanish and the quadratic term is exactly \(eT^2\). At each actual point, writing \(l=v(X)\), subtraction gives
\[
   V-V_{j+1}(X)=(V-V_j(X))\{fX+g(V+V_j(X))\}.
\]
Thus \(v(V-V_j(X))\ge(j+1)l\). No convergence of an infinite series is required.

Choose an integer d so large that
\[
      d\ge\sigma+3,\qquad d-\sigma>v(e),\qquad i+2d+v(e)<2^{d-2}.
\]
Put \(n=3\cdot2^{d-2}\) and
\[
            K(T)=b+cMT+M V_n(T),\qquad P_j(T)=W_j(K(T)).
\]
In particular \(K(X)=k+O_2((n+1)l)\). All polynomial coefficients are integral at two, since \(cM\) is integral and \(2^j/j!\) is integral at two. We also have the useful stronger estimate
\[
              v([T^r]P_j)\ge \lfloor j/2\rfloor-r .                \tag{5}
\]
In the product of the j factors \(K(T)-h\), at least \(\lfloor j/2\rfloor\) constant terms are even. A term of degree r can use a nonconstant contribution from at most r factors.

## 3. A single coefficient that cannot cancel

For any integer cut \(U\ge i+2^d\), define a rational polynomial of degree at most n by discarding powers above n in
\[
 G_U(T)=\left[P_i(T)-\sum_{\substack{0\le j\le U\\j\ne i}}
     P_j(T)\sum_{r=1}^n\left(\frac{MT}{j-i}\right)^r\right]_{\le n}. \tag{6}
\]
The bracket acts on the whole expression. We claim that the coefficient of \(T^n\) has **negative order for every such cut**.

The term at i and the terms with \(v(j-i)\le\sigma\) have integral coefficients. For any other j put \(d'=v(j-i)>\sigma\) and \(h=(j-i)/M\). Necessarily \(j>i\). The contribution to the coefficient of \(T^n\) is
\[
             -h^{-n}P_j(h)+O_2(0).                               \tag{7}
\]
Indeed the terms of \(P_j\) of degree at least n, after evaluation at h and division by \(h^n\), are integral. As \(K(h)\) is integral at two, \(v(P_j(h))\ge j\). To see this last fact, take an ordinary nonnegative integer congruent to \(K(h)\) modulo \(2^j\). The polynomial \(W_j\) has integral coefficients at two, and its value on that integer is divisible by \(2^j\).

Set \(j_*=i+2^d\). Then \(h=2^{d-\sigma}\) and the leading quadratic term gives
\[
 v\big(K(h)-k_0\big)=2d-\sigma+v(e),\qquad
 k_0=b+S2^{d-i}.
\]
We have \(0\le k_0<j_*<2^{d+1}\). In the falling product for \(P_{j_*}(h)\), every factor except the one at \(k_0\) therefore has the same order as its value at \(k_0\). Each nonzero integer difference has order at most d. Cancelling factorials gives
\[
 v(P_{j_*}(h))=
 j_*+2d-\sigma+v(e)-v(j_*)-v\binom{j_*-1}{k_0}
 \le j_*+2d+v(e).
\]
This is where ignoring a near-zero factor could have given a false result.

For any other j in (7) the order of the first term is at least \(i+2^{d'}-n(d'-\sigma)\). The function \(2^r-n(r-\sigma)\) has a strict minimum at \(r=d\), with an increase of at least \(2^{d-2}\) at any other integer r. This follows from its consecutive difference \(2^r-n\). At the same order d a different j is at least \(i+3\cdot2^d\). Both gaps exceed \(2d+v(e)\). The upper bound at \(j_*\) after subtracting \(n(d-\sigma)\) is negative. Thus (7) at \(j_*\) is the sole term of lowest order. This proves the claim.

## 4. One cut for different widths

Here is the step that lets us use the leading coefficient across many different widths. For a sufficiently large actual width m, choose \(U_m=8(n+1)m\), with n fixed by the conic as above. By (1),
\[
    m-\sigma\le l=v(X)\le 2m,\qquad
    (n+1)\lfloor\log_2 U_m\rfloor<l
\]
eventually. We may also require \(U_m\ge j_*,\ 2(U_m+2m)<2^m\) and \(v(V)\ge l\). These hold for all sufficiently large m, since n, i and the conic are fixed.

**At the local cut.** Apply (2) at \(U_m\) with \(H=2nm\). Multiplication by z removes the denominator at i. All ratios \(z/(j-i)\) for \(j\ne i\) have order at least \(l-\lfloor\log_2 U_m\rfloor>0\). Thus \(z/(z-(j-i))\) is, to order \(nl\), the negative geometric sum of its first n powers of \(z/(j-i)\), starting at power one. The omitted error is at least \((n+1)(l-\lfloor\log_2 U_m\rfloor)>nl\).

Replacing k by \(K(X)\) in the weights costs at least \((n+1)l\) because \(W_j\) has coefficients integral at two. Discarding powers of T above n in the resulting finite product costs at least \((n+1)l-n\lfloor\log_2 U_m\rfloor>nl\) at X. Consequently \(v(G_{U_m}(X))\ge nl\).

**At every larger cut.** For \(j>U_m\), equation (5) bounds every retained coefficient of the j-th term of (6) below in order by
\[
                \lfloor j/2\rfloor-n(1+\lfloor\log_2 j\rfloor).
\]
This is at least \(j/4\) for all sufficiently large j, hence exceeds \(2nm\) when \(j>U_m\) and m is sufficiently large. Increasing the *polynomial* cut now gives
\[
                    v(G_U(X))\ge nl\qquad(U\ge U_m).               \tag{8}
\]
We never evaluate a longer rational sum across a new pole at the old point. Only its finite polynomial model is extended.

## 5. Finiteness and where it applies

If arbitrarily large widths survived on the fixed conic, we could select \(n+1\) points X with distinct orders l, since \(l\ge m-\sigma\). Use their maximum cut U in (8). Any polynomial G of degree at most n with \(v(G(X))\ge n v(X)\) at those points must have integral leading coefficient at degree n. One proof removes the point \(X_0\) of largest order and takes
\[
                  \frac{G(T)-G(X_0)}{T-X_0}.
\]
At each other X the denominator has order exactly \(v(X)\), so the quotient satisfies the same condition at degree \(n-1\). The top coefficient is preserved. At degree zero the assertion is immediate. This contradicts section 3 and proves finiteness on this conic. There were only finitely many conics for the fixed sample and start.

In fact above a sufficiently large threshold for each conic there are at most n different orders l. By \(l=m+i-v(S)+v(u)-\sigma\) and \(v(u)\le s\), each such order comes from at most \(s+1\) widths. The bound counts possible widths without locating the last one.

## 6. Intervals around rational slopes

Fix a positive integer d. Choose \(s_0\) so large that \(2^{2s-2^s}<1/(2d)\) for all \(s\ge s_0\). Exclude the finitely many widths that admit a sample below \(2^{s_0}\), on either start. For any remaining loss we have
\[
    0 < \{2^s t/2^m\} = u/2^{m-s}< 2^{2s-2^s}<1/(2d).
\]
Here \(s\le\lfloor\log_2 m\rfloor\) and the strict small-offset estimate is [sample_margin](SampleWindows.lean). For a rational \(\lambda=A/d\) with \(2^s\lambda\) nonintegral, its fractional part is between \(1/d\) and \(1-1/d\). Moving t by the amount in the introduction changes the scaled value by less than \(2^s/(2dm)\le 1/(2d)\), which makes the displayed inequality impossible. If \(2^s\lambda\) is integral, equality or a displacement to the left gives fractional part zero or greater than \(1-1/(2d)\), again impossible. This proves the interval claim at the beginning. It is uniform over the numerators for a fixed d.

## Checked statements and controls

The proof is in Lean under `Stripes.Fixed`. [fixed_sample and escapes](FixedEscape.lean) quantify over changing multipliers and addresses. [loss_escape and rational_windows](FixedSlopes.lean) give the root-count and interval statements. [concrete, thirds and repeating_sixteen](FixedExamples.lean) specialize them. The two [proof records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#fixed-sample-finiteness) have 75 and 57 targets.

**A concrete onset for small denominators.** If \(d\le256\), m can start at 28. The [previous sample bound](FromSixteen.lean) gives \(s\ge4\). At \(s=4\), [second_strip](QuickMask.lean) forces the first nine low-part digits to vanish. For \(s\ge5\) the bound is stronger. Thus \(u/2^{m-s}<1/512\le 1/(2d)\), as needed in section 6. For example, both counts are full throughout
\[
                   |t-2^m/3|<2^m/(6m),\qquad m\ge28.
\]
At \(8192/65535\) the 16-place repeating word is 0010000000000000. The interval result for this slope uses the eventual theorem. A concrete width from which it holds has not been calculated here.

**Lean and the pencil calculation.** The [cubic proof](FixedCubic.lean) clears powers of two before expanding. With \(l=2^{m-i},\ x=z/2^m,\ W=2^{2i-s}w\), it writes \(N=Slx+Wl^2,\ z=2^ilx\). The remainder is a multiple of \(l^4\). The [constant and linear terms](FixedLinear.lean) cancel, and the [integer quotient](FixedPackets.lean) belongs to a [finite interval](FixedList.lean). This is the rescaled version of section 1. The normalization in [FixedSource](FixedSource.lean) uses (4) to prove the required relative order directly. The chosen exponent in [FixedGap](FixedGap.lean) is \(d=R+2\). The [common cutoff proof](FixedCommon.lean) gives sufficient size inequalities, and [FixedInterpolation](FixedInterpolation.lean) removes one largest-order point at a time.

**Independent controls.** [The arithmetic](fixed_check.py) uses an auxiliary curve with \(i=\sigma=4,\ d=7,\ n=96,\ V=e X^2\). For \(e=1\), the chosen index 132 contributes order −152 and the nearest competing order is −122 at 68. The sum keeps order −152 at cuts 132, 133, 260 and 388. Replacing e by 2 raises both prices by one. With \(e=0\), which violates the nonvanishing assumption, the special numerator vanishes and no term has negative order. Both starts gave these outcomes. [The reader checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#interval-and-pole-controls) verify 5,080 intervals and 1,320 individual step decisions. These controls do not establish the infinite result.

## Unresolved

The sample may grow with m. This argument does not rule out that possibility or give the first width beyond which a specified sample is gone. The right side of a dyadic slope is also open here. The finite computation for widths 28–511 and the earlier kernel exclusions through sample 15 retain their own independent scopes.
