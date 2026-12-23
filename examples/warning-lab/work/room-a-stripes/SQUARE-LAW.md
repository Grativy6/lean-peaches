# One possible offset per sample and block

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the thirteen offsets](squares.html) · [Proof routes](MAP.md) · [Two proof replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#square-law) · [Finite checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-wider-band). This work follows the address-138 cutoff.

Append m zero bits to a positive integer t, then look at that number and the next one. The question is whether each allowance k has all k distinct roots in the 2-adic integers of
\[
                 k!\sum_{j=0}^{k}\binom Xj .
\]
A multiplier t fails if either allowance loses any roots. We count it once even if both fail.

**In Lean.** For every \(m\ge28\) let \(p=\lfloor\log_2 m\rfloor,\ c=2^p,\ B=2^{m-p}\). [The first B multipliers](LONG-PREFIX.md) are full. Through \(2B\), at most \(2c\) multipliers can fail. On a larger range, at most \(4m^2/p\) can fail through \(2^{m+1-\lceil\log_2(2p)\rceil}\) for \(m\ge32\). The reason is a necessary square congruence. Even when the right side is even, each sample in each block can supply at most one offset per start.

**Finite arithmetic.** For every m from 28 through 511 and **all** \(1\le t\le 2^{m-3}\), two independent calculations using the proved condition eliminate every possible failure. All thirteen short offsets come from the same sample. Three give integral addresses. They fall short of a second necessary condition by 13, 14 and 15 powers of two. The computations are outside Lean.

| Zeros m | Old second-interval upper bound | New upper bound through 2B alone | Larger range through | Upper bound from counting samples and blocks |
| ---: | ---: | ---: | ---: | ---: |
| 28 | 2,177 | 32 | \(2^{25}\) | 32 |
| 91 | 68,157,440 | 128 | \(2^{88}\) | 1,568 |
| 511 | greater than \(2^{254}\) | 512 | \(2^{508}\) | 30,752 |
| 512 | 0 | 1,024 | \(2^{508}\) | 61,504 |

Each upper bound stands on its own. Take the smaller applicable one. The earlier bound is already zero through \(2B\) at powers of two from 32. At 28 the two ranges coincide. The finite check ends before 512.

## What a failure would have to supply

The following names are in `Stripes.SquareTest`. Set
\[
  4\le q\le p,\quad 2p\le 2^q,\quad K=2^{p-q+1},\quad
  1\le t\le BK=2^{m-q+1}.
\]
Fix \(b\in\{0,1\},\ k=b+2^m t\). Write \(v=v_2\), with infinite order for zero. If k fails, [witness](SquareTrace.lean) and [Trace.container](BlockReadings.lean) retain an ordinary address a, sample i, block z and offset u with
\[
\begin{gathered}
  2^q\le i<2c,\quad 1\le z<K,\quad t=Bz+u,\quad
  0<u<2^{m+2-2^q},\\
  S=1+bi,\qquad S(a-i)=2^{m+i}u,\quad
  2^iu<St,\qquad 8c-2<a\le k.
\end{gathered}
\]
Here z is the block number. The earlier [written calculation](OUTER-SQUARE.md) used z for the address difference, now called x. In particular
\[
          (2^i-S)u<BSz,\qquad \operatorname{oddPart}(S)\mid u.       \tag{1}
\]
For \(w_j(y)=(-2)^j\binom yj\) the same witness gives
\[
 v\left(\sum_{j=0}^J \frac{w_j(k)}{a-j}\right)\ge 2m
 \qquad (J=4m-q+2\text{ and } J=8c-2).                          \tag{2}
\]
Both truncations follow directly from the same necessary split. Only the longer one enters the square coefficient. The shorter one checks proposed addresses.

## The square law in Lean

Let \(J_*=8c-2,\ D=i\binom{i-1}b,\ \sigma=(-1)^b,\ H_j=\sum_{\ell=1}^j1/\ell,\ L=H_b-H_{i-b-1}\). Define
\[
 T_1=\sum_{\substack{0\le j\le J_*\\j\ne i}}\frac{w'_j(b)}{i-j},
 \qquad T_2=\sum_{j=0}^b\frac{w_j(b)}{(i-j)^2}.
\]
The derivative notation abbreviates the explicit values in the proof. At j = 0 it is zero, at j = 1 it is −2, and for \(j\ge2\) it is \(-\sigma 2^j/(j\binom{j-1}b)\). The [coefficient](OuterCoefficient.lean) is
\[
 C=2^p\left(-L+\frac{\sigma D}{S}T_1-\frac{\sigma D 2^i}{S^2}T_2\right).
\]
Its [reduced denominator is odd](IntegralCoefficient.lean). [Trace.sharp](SharperSquare.lean) proves
\[
                          C u^2\equiv z\pmod {2^{m-p}}.             \tag{3}
\]
[The earlier bridge](SquareCriterion.lean) covers every \(2\le q\le p\) at precision \(m-3p-10\). [second_test](SecondTest.lean) specializes to \(q=p,\ z=1\) and odd u, closing the previously written implication. The improvement to (3) uses \(i\ge2p\).

Here are the costs behind the extra digits. Write \(Q=2^m,\ I=2^i,\ N=Qt,\ x=a-i\). Let W be the longer sum in (2), and let R omit the term at i. The exact error terms \(\delta,E\) satisfy
\[
 Dw_i(k)=-\sigma I N (1+NL+\delta),\qquad
 R=\sigma S/D + NT_1-xT_2+E .
\]
* [Product expansion](PreciseProducts.lean) gives \(v(\delta)\ge2m-2p\). Each nonconstant factor uses a denominator smaller than \(2^{p+1}\).
* [Weights](HighWeights.lean) give \(v(w_j(k)-w_j(b)-Nw'_j(b))\ge2m+j-2\lfloor\log_2 j\rfloor\) for positive j. The denominator is j or \(j(j-1)\), with at most one even factor. [The fraction expansion](PreciseSum.lean) charges the pole \(i-j\), the mixed term and the quadratic denominator remainder separately. This yields \(v(E)\ge2m-p\).
* [Shared denominators](IntegralCoefficient.lean) give \(v(L),v(\sigma DT_1/S)\ge-p\). Also \(v(D)\ge b,\ v(x)\ge m+i-p-b\) and \(v(t-u)\ge m-p\).

The [exact identity](SquareBalance.lean) uses \(Sx=IQu,\ c(t-u)=Qz\) to give
\[
\begin{aligned}
 Q^2I(Cu^2-z)
 &=\sigma Dcx(W-E)+cIQt\,\delta\\
 &\quad-Q^2Ic(t-u)\left(\frac{\sigma D}{S}T_1u-L(t+u)\right).
\end{aligned}
\]
Every term on the right has order at least \(2m+i+(m-p)\). Removing the common scale proves (3).

## Why one offset survives at most

Suppose two distinct positive offsets u and w pass (3) for the same \(b,i,z\). Set
\[
 n=m-p,\quad h=m+3-2^q,\quad d=v(z)\le p-q,\quad r=v(u).
\]
Their sum is below \(2^h\), and \(h+d<n\) since \(q\ge4,\ 2^q\ge2p\). Thus \(v(Cu^2)=d\). Subtract the two congruences and multiply by \(u^2\). This gives
\[
             n+2r\le d+v(u-w)+v(u+w).
\]
Both orders on the right are below h. At least one is at most \(r+1\), because the two numbers add to \(2u\). This would force \(n+2r\le d+h+r\), a contradiction. [same_target](SquareTarget.lean) works even for even u and even z.

Each failed t therefore determines a choice of start, sample and block that no other failed t can use. [together](CountBlocks.lean) gives the bound
\[
                         2(2c-2^q)(K-1).
\]
At \(q=p\) this gives \(2c\). At \(q=\lceil\log_2(2p)\rceil\) for \(m\ge32\), \(Kp\le c\le m\), giving the claimed polynomial count in an exponentially growing interval. The [earlier proportion bound](LargeNeighbourhood.lean) was \(8/m\).

## The wider finite check

Fix \(q=4\), permitted for all \(28\le m\le511\). We count tuples \((m,b,i,z)\) before selecting u.

| m | Tuples | Square soluble | Short by (1) | Whole address | Still possible |
| --- | ---: | ---: | ---: | ---: | ---: |
| 28–31 | 128 | 36 | 0 | 0 | 0 |
| 32–63 | 9,216 | 1,312 | 0 | 0 | 0 |
| 64–127 | 100,352 | 12,928 | 0 | 0 | 0 |
| 128–255 | 921,600 | 107,392 | 0 | 0 | 0 |
| 256–511 | 7,872,512 | 901,632 | 13 | 3 | 0 |
| **All** | **8,903,808** | **1,023,300** | **13** | **3** | **0** |

If \(v(C)>d\) or \(d-v(C)\) is odd, there is no solution. Otherwise \(u=2^r y\) with \(2r=d-v(C)\) and y odd. The unit equation at precision \(n-d\) requires the two units to agree modulo eight. Once a square root is found, its two signs modulo \(2^{n-d-1}\) cover all solutions. Indeed for odd roots the difference and sum are even, with one of order one. Their product must have order at least \(n-d\).

[The first calculation](band_check.py) uses the defining derivative sum and lifts a root one bit at a time. It verifies that the strict size limit lies below half of the step between equal-sign representatives. It computes (2) term by term with the binomial recurrence, scaling by \(2^{v(a-i)}\) to clear powers of two. [The second](band_verify.py) uses partial fractions and a Newton lift. It enumerates all four odd representatives at each precision and tests the original strict inequality. Its short sum is a backwards recurrence
\[
 R_{J+1}=0,\qquad R_j=\frac1{a-j}-\frac{2(k-j)}{j+1}R_{j+1}.
\]
It keeps numerator and denominator separately, with precision \(2m+v(\prod_{j=0}^J(j+1)(a-j))\). Thus \(R_0\) measures the same sum with no modular division. Both methods use exact integers and agree on all 1,824 coefficient residues, the 13 offsets and the three readings.

All 13 have \(b=1,\ i=19,\ z=16,\ p=8\). Their widths are 316, 317, 343, 373, 374, 387–390, 459 and 485–487. The first ten fail \(5\mid u\). At the last three the **same** 141-digit u gives three different addresses. The required orders are 970, 972 and 974. The measured orders are 957, 958 and 959. The [record](../../receipt-archives/2026-12-22-room-a-stripes/band-check.json) includes each u in decimal. The [reader](squares.html) recomputes this sample across 256 through 511 without fetching the record.

## Why 1,975 returns

This is a **written simplification**. Neither proof replay nor either full arithmetic search needs it. Let \(A_i=\sum_{j=1}^{i-1}2^j/(i-j)\) and put
\[
 R_{0,i}=H_{i-1}-A_i,\qquad
 R_{1,i}=H_{i-1}-1-\frac{A_i-1}{i+1}+\frac{2^i}{(i+1)^2}.
\]
Then \(C\equiv 2^p R_{b,i}\pmod {2^{m-p}}\). In particular the rational number before scaling depends only on the start and sample.

To see this, [partial fractions](OUTER-SQUARE.md) express \(C/2^p\) as the displayed quantity plus terms involving \(U_s=\sum_{j=1}^s2^j/j\) at \(s=J_*,J_*-1,J_*-i\). For any positive N the polynomial identity
\[
 U_N=\int_0^2(1+t+\cdots+t^{N-1})\,dt
 =2\sum_{\substack{1\le j\le N\\j\ {\rm odd}}}\binom Nj/j
\]
follows by substituting \(t=1+x\) and expanding \(((1+x)^N-1)/x\). At \(N=2^a\) each odd j gives \(v(\binom Nj)\ge a\) by \(j\binom Nj=N\binom{N-1}{j-1}\). Subtract the tail from \(s+1\) to a sufficiently large power of two. Since \(j-\lfloor\log_2 j\rfloor\) never decreases,
\[
                   v(U_s)\ge s+1-\lfloor\log_2(s+1)\rfloor .
\]
Here \(s+1\ge6c\), so the order is at least \(6c-p-2\). After scaling by \(2^p\), even division by \(i+1\) costs at most one further bit overall. This leaves more than \(m-p\) bits. [A third calculation](band_fraction.py) matches all 1,824 residues using 992 rational inputs.

In the common sample \(16R_{1,19}=-206538059723/765765\). The multiplicative order of two modulo the odd denominator is 120. After dividing (3) by 16, the test is simply
\[
              2^{m-12}\mid 206538059723u^2+765765.
\]
The old near miss \(u=1975\) has order 13 on the right, enough for the older test at m = 30 but short of 26 in the strengthened test there. Every new offset must agree with one of its signs modulo \(2^{12}\), by the same sum and difference argument. The ten fractional cases end in 2,121, the negative sign modulo 4,096. The three whole cases end in 1,975. Their common order is 475. All 64 older short addresses already fail the sharpened square congruence at their own widths.

## Unresolved

The necessary square condition can pass without an actual loss. Even an integral address can then fail (2). We have no uniform resolution of the second interval at all larger m and no example of a first failure in the larger band. The finite checks and the rational simplification are outside the Lean theorems. This concerns root counts only. The main room handles actual hits.
