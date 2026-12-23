# Can a third one-bit sustain both cancellations?

## About this study

22 December 2026 · Hearthline, Room A, under Chris Pang’s local stripe assignment. [Guide](README.md) · [Earlier parity bound](FLOW.md) · [Two-one-bit rule](MIRROR.md) · [Lean inventory](TripleAudit.lean).

[Both readers accepted 28 named targets](../../receipt-archives/2026-12-22-room-a-stripes/TripleAudit.json). The infinite-range conclusions combine the lemmas, written reductions and numerical evidence below.

**Result with mixed evidence.** The first possible failure of the pair-only bound needs an index three whose left child has index zero. Consider an address with exactly three set bits,
\[
 a=2^d+2^q+2^r,\qquad r<q<d .
\]
Here d is the **position of the top bit of the address**. The later depth where the left child goes to zero is denoted by i.

* If this first failure occurs at such an address, then **\(r\ge9,\ q\ge521,\ d\ge2^{520}\)**. In particular both the address and the allowance are at least \(2^{2^{520}}\). The written argument eliminates r = 0 for all gaps. Two numerical routes plus a stability proof eliminate \(1\le r\le8\) for every q.
* More generally in the range \(q\ge 2\cdot2^r+r-1\), for fixed r and a fixed low r-bit word of k, at most **one q** can pass the new test. All of this range is excluded also for \(9\le r\le15\).
* For \(r\ge16,\ q\ge2\cdot2^r+r+5\), a fixed \((r,q)\) admits at most **one reflected pair** of low r-bit words. The surviving lower word must lie in a narrow interval of the ordinary binomial distribution. [Separation lemma](MiddleSpacing.lean).

Throughout this note the first possible failure means the **first transition with an index at least three and a zero left index**. It may preserve the count and send a four to the right. An actual odd loss could occur later at a different address. The bound addresses **only** three-one-bit locations for that first transition. Four or more one-bits can occur much sooner. No global improvement to the depth cutoff in [Flow](FLOW.md) is claimed. Neither an odd deficit nor universal parity is established.

[Lean](ThreeGate.lean) checks the transfer back to the birth of the top bit, given the cap on the parent, as well as several order and uniqueness implications. [BinomialPrefix](BinomialPrefix.lean) and [SameFraction](SameFraction.lean) give the ordinary prefix restriction. The passage from the moment estimates through the Taylor and product reductions, and the finite tables, remain outside Lean.

## 1. Rewind to the birth of the top bit

Write \(v=v_2,\ v(0)=+\infty\). Let
\[
 J=2^r,\quad P=2^q,\quad A=P+J,\quad a=A+2^d,\qquad
 w_l(k)=(-2)^l\binom kl .
\]
Use \(H_x(k)=\sum_{l\ne x}w_l(k)/(x-l)\) and \(V_x(k)=\sum_{l\ne x}w_l(k)/(x-l)^2\), over nonnegative l. The first possible failure from [the earlier result](FLOW.md) has \(a\ge2^{72}\). Thus \(d\ge72\). If \(L(a,i)=3,\ L(a,i+1)=0\), then
\[
 6d<i,\quad v(H_a(k))\ge2i-3d,\qquad v(V_a(k))\ge i-3d . \tag{1}
\]
Indeed \(2^d\le a\le(i+1)(d+1)\), and \((6d+1)(d+1)<2^d\). The two moment inequalities follow as in section 4 of [Flow](FLOW.md), from the minimizing third moment. In particular both required orders greatly exceed d.

The index at depth \(d+1\) must already be at least three. The later steps to i are left turns and cannot increase it. A has just two one-bits, so its index at depth d is at most two. The balance at the split therefore forces the indices
\[
 (L(A,d),L(A,d+1),L(a,d+1))=(2,0,3).
\]
This is [at_birth](ThreeGate.lean). The [mirror rule](MIRROR.md) applies. Only its non-losing cases can matter.

For even A (\(r\ge1\)), we must have \(q\ge J+r\). Put \(g=q-J,\ b=k\bmod J,\ B=k\bmod P,\ u=v(k-B)\). The earlier rule gives
\[
 \begin{aligned}
 &v(B-b)=g,\quad u\ge q,\quad v(H_A(B))=u-g-r,\\
 &2d=P+q+u,\quad C=v(w_A(k))=P+u-r=2d-q-r,\\
 &v(H_A(k))\ge d-q-r,\quad
 v\binom{k}J=g-r .
 \end{aligned}\tag{2}
\]
In particular \(t=u-q\) is even. For \(q\le6\), the initial table gives only depths below 72, so take \(q\ge7\). For odd A use section 3.

## 2. The second test can be very short

The linear test from (2) determines the input word modulo \(2^{d-J}\). This follows from the [exact change of the regular sum](MIRROR.md) at inputs sharing their low r bits. We need only the initial \(u+p\) of those bits. Set
\[
 U=w_A(k)/2^C,\qquad W_0=w_J(k)/2^{q-r}.
\]
For even A both are odd integers. For \(p\le\min(q+r,d-q)\),
\[
 2^{q+r}V_a(k)\equiv
 U+W_0+2^{q-r}(A/2^r)^{-2}\pmod{2^p}. \tag{3}
\]
In fact the A term contributes U exactly. The J denominator is \(P+2^d\), so its scaled term agrees with \(W_0\) to order \(d-q\). The displayed last term is index zero. For every remaining positive index l other than a,
\(v(a-l)\le\lfloor\log_2 l\rfloor\). This follows by reading the prefixes of the three one-bits. The only exceptions among smaller l are J and A. Hence every remaining scaled term has order at least \(q+r\) since \(l\ge2\lfloor\log_2 l\rfloor\).

For \(p\le q-r\) the last term disappears. To evaluate U modulo \(2^p\), replace k by its word through \(u+p\) bits. Every factor \(k-j,\ 0\le j<A\), has order at most u since its residue modulo \(2^{u+1}\) is \(B+2^u\ge A\) for k itself. Changing all factors at that precision preserves the normalized unit. The same precision is sufficient for \(W_0\). The finite checks require \(u+p\le d-J\). In the wide range used below the inequality holds directly for all requested precisions. For instance \(u\le2q,\ J\le q,\ p\le q-r\), and \(d\ge2^{q-1}+q\) suffice for \(q\ge7\).

An instructive near miss occurs at \(r=2,\ q=11,\ b=3\). The order of \(U+W_0\) is eleven, but index zero costs only nine. At ten bits the full scaled sum is 512. Dropping index zero without its precision condition would conceal the early mismatch.

## 3. Odd A is ruled out at every gap

Now \(J=1\). The [central case](MIRROR.md) requires
\[
 B=P/2,\quad d=P+q-1,\quad u=d-1,\qquad
 k=B+2^u z,\qquad z\text{ odd}.
\]
As \(d\ge72\), \(q\ge7\). Put \(y_0=B+2^u=(a-1)/2\).

The sign of \(w_A\) is now negative. Its normalized value at \(y_0\) is **5 modulo 8**. Here are details. In \(\binom{y_0}{P+1}\), remove the first factor \(y_0/(P+1)\) and use \(\binom{2^u+B-1}P\). After dividing the latter by \(2^{u-q}\) its odd part is
\[
 -\prod_{j=1}^{B-1}(1-P/j)^{-1}
 \prod_{\substack{0\le j<P\\j\ne B-1}}
 \left(1+\frac{2^u}{B-1-j}\right).
\]
The second product is one modulo eight. In the first product only \(j=P/4\) matters, giving \(1/(1-4)\equiv5\). The odd part of \(y_0/(P+1)\) is one. Incorporate the minus sign of the weight. At general k only the factor \(k-B\) changes the normalized value modulo eight, multiplying it by z. The J term is \(-1\bmod8\). The same denominator estimate as in (3) gives
\[
 2^q V_a(k)\equiv 5z-1\bmod8 .
\]
Thus (1) requires \(z\equiv5\bmod8\), or \(v(k-y_0)=u+2=d+1\).

That distance forces the opposite answer to the linear test. For \(k\ne y_0\) in this class,
\[
 2^{q-1}\frac{H_a(k)-H_a(y_0)}{k-y_0}\equiv5-1=4\bmod8 .
\]
Indeed the J term is \(-2^q/(a-1)\equiv-1\). The A term is 5. To see this, write \(w_A(Y)=(Y-B)R(Y)\) and divide \(R(k)\) and \(R(y_0)\) by \(R(y_0)\). Every remaining factor at \(y_0\) has order at most q. Hence
\[
 \frac{w_A(k)-w_A(y_0)}{(k-y_0)R(y_0)}=1+O_2(u-q),
\]
where the error has order at least \(u-q\). The scale cancels exactly since \(v(w_A(y_0))=2d-q\) and \(u=d-1\). The other divided differences have nonnegative order before scaling by [Vandermonde](StripeCongruence.lean) and the denominator estimate. Their scaled orders exceed three.

By symmetry at the center \(v(H_a(y_0))=a-1-\rho(y_0)=a-3\), where \(\rho\) counts one-bits. Consequently \(v(H_a(k))=d+4-q\), contradicting (1). If \(k=y_0\), the quadratic test had already failed. [Arithmetic implication](SameFraction.lean) · [32 full modular controls](../../receipt-archives/2026-12-22-room-a-stripes/central-slopes.json) · [Program](central_slope.py).

## 4. One gap per low word in the wide range

Assume \(r\ge1,\ q\ge 2J+r-1\). By [the widely separated formula](MIRROR.md),
\[
 S=S_b(J),\quad B=b+2^g S,\quad u=2g-r+1,\quad
 t=q-2J-r+1 .
\]
S is odd and \(1\le S<2^J\). Write \(k=B+2^u z\), z odd. We shall determine z through \(t+2\) bits **independently of q**.

### The second correction

For clarity put \(H=H_J(b)\), \(D=J\binom{J-1}b\), and define
\[
 R_x=-\sum_{l=0}^b\frac{w_l(b)}{(J-l)^2},\quad
 R_y=\sum_{l\ne J}\frac{w'_l(b)}{J-l},\quad
 L=\sum_{\substack{0\le l<J\\l\ne b}}\frac1{b-l}.
\]
The second sum converges in the binary metric. Its exact finite expression is
\[
 R_y=\sum_{l=0}^b w_l(b)\frac{2^{J-l}}{J-l}
       \left(\frac1{J-l}-\sum_{n=1}^{J-l-1}\frac{2^{-n}}n\right)
\]
by the logarithmic calculation of [Isolation, section 3](ISOLATION.md). Only \(b<J\) was used in that calculation before the final simplification. We have \(H=(-1)^bS/D,\ v(H)=-r\). Put
\[
 z_* = 2^{r-1}S\left(\frac{2^J R_x+S R_y}{H}-SL\right).
\]
Then the forced allowance satisfies
\[
 z\equiv z_*\pmod{2^{g-r+1}}.\tag{4}
\]

For a proof write \(Z=k-b=2^gS+2^u z\). Remove the J term from \(H_A(k)\). The remainder is
\[
 H+P R_x+2^g S R_y+O_2(2g-r).
\]
For \(l<A,\ l\ne J\) expand the denominator at \(J-l\), of order at most r below J and at most \(\lfloor\log_2 l\rfloor\) above J. The coefficients of degree n in \(w_l(b+Z)\) are integral with order at least \(\lfloor l/2\rfloor-n+\rho(l)\) by counting even factors. The quadratic and higher terms after division therefore cost at least \(2g-r\). For the mixed term use \(v(w'_l(b))\ge l-\lfloor\log l\rfloor\) for positive l, from the Vandermonde change bound or the differentiated binomial expansion. The fixed denominator displacement contributes q powers. The terms at \(l\ge A\) are negligible by \(l-2\lfloor\log l\rfloor\), omitting A in the actual sum. The replacement of Z in the linear term uses \(u=2g-r+1,\ v(R_y)\ge0\).

The removed term is
\[
 \frac{w_J(k)}P
 =-H\left(1+2^{g-r+1} z/S\right)
       \prod_{\substack{0\le l<J\\l\ne b}}\left(1+\frac Z{b-l}\right).
\]
Retain only the two first corrections \(2^{g-r+1}z/S\) and \(2^gSL\). Every discarded contribution after multiplying by H has order at least \(2g-3r+2\), since each factor change costs at least \(g-r+1\). The left side of the resulting equation for \(H_A(k)\) has at least that order by (2). Divide by the coefficient of z of order \(g-2r+1\) to obtain (4). In particular \(g-r+1=J+t\ge t+2\).

### The factor that changes one digit

Let \(c=B-J,\ h=2^t z\). We have \(0\le c<P\) and \(k-J=Ph+c\). By the identity for two nested binomial choices,
\[
 \frac{U}{W_0}=\frac{2^{-t}\binom{Ph+c}P}{\binom{P+J}J} .
\]
The denominator is one modulo \(2^{q-r}\). For a positive integer p define the odd unit
\[
 E_p(x)=\prod_{1\le l<2^{p-1}x}(1-2^{p-1}/l)^{-1},\qquad x=S/2^J .
\]
The strict inequality is essential at a dyadic endpoint. The numerator in the preceding fraction equals
\[
 -z\ \prod_{j=1}^c(1-P/j)^{-1}
     \prod_{\substack{0\le l<P\\l\ne c}}\left(1+\frac{Ph}{c-l}\right) . \tag{5}
\]
For \(p\le q-r\) the first product agrees with \(E_p(x)\) modulo \(2^p\). Only indices divisible by \(2^{q-p+1}\) contribute. The cutoff \(c=2^gS-(J-b)\) gives precisely the displayed strict inequality, since both \(2^g S\) and the relevant indices are multiples of J and \(1\le J-b\le J\). The products \(E_p\) agree at every common precision by deleting the odd indices at each finer step.

Take \(p=t+2\). In the last product of (5) just one factor changes the answer modulo \(2^p\), the unique distance \(P/2\) to c on one side or the other. It contributes \(1+2^{t+1}\) because z is odd. Combining (1), (3), (4) and (5) gives
\[
 1-z_* E_{t+2}(x)(1+2^{t+1})\equiv0\bmod2^{t+2}.
\]
Equivalently
\[
 v(1-z_* E_{t+2}(x))=t+1 .\tag{6}
\]
All required precisions fit: \(t+2\le q-r\), \(d-q\ge q\), and the target from (1) is larger than \(3d\). Because the products agree at the lower precision, two different t cannot satisfy (6) for fixed \((r,b)\). [mismatch and unique_gap](ThreeGate.lean) give the finite arithmetic version.

## 5. How finite checks cover infinitely many q

### All gaps for \(1\le r\le8\)

For each r, take \(7\le q\), also requiring \(J+r\le q\). For a direct test at q, lift \(2^q H_A\) first to find B and then the allowance through \(u+p\) digits. Only the normalized units U and \(W_0\) and the correction from index zero are needed. For precision n of the scaled regular sum, the terms with \(l+q-\lfloor\log l\rfloor\ge n\) and \(l\ne J\) cannot matter. All actual lift widths are much smaller than A, as the programs check. This avoids computing a binomial sum with an enormous top index by enumeration.

At \(t\ge15\), corresponding to \(q\ge 2J+r+14\), the last product of (5) is one modulo \(2^{16}\). Formula (4) gives z through at least 16 bits. Thus the single necessary test \(z_* E_{16}(x)\equiv1\bmod2^{16}\) is independent of q for all these gaps. The first such t is odd, already excluded by (2). The [second program](slope_verify.py) evaluates the explicit rational \(z_*\) and the product, and verifies the same result at the next even case \(t=16\) for every low word. The largest observed order of \(1-z_* E_{16}(x)\) is eight.

| r | Last q in finite scan | Initial words checked | Largest order in the 16-bit stationary test |
| ---: | ---: | ---: | ---: |
| 1 | 19 | 26 | 1 |
| 2 | 24 | 72 | 3 |
| 3 | 33 | 184 | 4 |
| 4 | 50 | 496 | 4 |
| 5 | 83 | 1,504 | 4 |
| 6 | 148 | 5,056 | 8 |
| 7 | 278 | 18,304 | 7 |
| 8 | 535 | 69,376 | 7 |

Of the 95,018 initial words, 61,820 passed the depth and parity filters and required evaluating the quadratic condition. Start with \(p=\min(16,q+r)\). Four unresolved words at r = 8 were carried through 20 bits, with orders 19 at \((q,b)=(331,56),(331,199)\) and 16 at \((374,109),(374,146)\). Thus none meets (1). For all other words the first test already failed or there was no eligible depth. The higher 20-bit test is needed only at those four words.

[Probe](slope_probe.py) · [Exact traces](../../receipt-archives/2026-12-22-room-a-stripes/slopes.json) · [Second evaluation](slope_verify.py) · [Verification report](../../receipt-archives/2026-12-22-room-a-stripes/slopes-checked.json).

The programs share the proposed words. The probe uses modular falling products and odd factorial blocks. The verifier independently checks the lift at B and at each selected k using a nested polynomial evaluation after clearing the factorial denominator. It checks the normalized units using (5) grouped by denominator order. Its 135 binomial controls compare with direct integer binomial coefficients. Each address condition is necessary. There is no claim that a slope check alone would certify a loss.

Together with section 3 this implies \(r\ge9\) if the first dangerous address has three one-bits. Now \(q\ge J+r\ge521\) and \(2d\ge2^q\), giving \(d\ge2^{520}\) by [next_scale](ThreeGate.lean). The smaller-depth inputs \(q\le6\) used at the start are covered by [Mirror](MIRROR.md) for positive r and by the central formula for r = 0.

### Wider gaps, without scanning q

For \(r\ge9\), work to any precision \(p\le2r-1\) in the wide range. From \(v(R_y)\ge0,\ v(R_x)\ge-2r,\ v(H)=-r\), and (4),
\[
 z\equiv z_*\equiv -M L S^2\bmod2^p,\qquad M=J/2. \tag{7}
\]
Indeed the two omitted terms in \(z_*\) cost at least \(2r-1\) and \(J-1\). Put \(l_p=\lfloor2^{p-1}S/2^J\rfloor\), using \(p<J\). The entire normalized numerator in (5) through p bits is given by
\[
 R(z,t,l_p)=2^{-t}\binom{2^{p-1+t}z+l_p}{2^{p-1}}\pmod{2^p} .\tag{8}
\]
Use the positive odd representative of z modulo \(2^p\). To verify (8), delete all factors whose changes cost p bits or more, leaving exactly the indices divisible by \(2^{q-p+1}\) in the three products in (5). The respective endpoint counts are \(l_p\) and \(2^{p-1}-1-l_p\). The denominator \(\binom{P+J}J\) is one at this precision. We need \(R\equiv-1\).

For the reflected lower word \(b'=J-1-b\), S changes to \(2^J-S\), L changes sign, z becomes \(-z\) modulo \(2^p\), and \(l_p\) changes to \(2^{p-1}-1-l_p\). Formula (5) shows the same normalized residue. Equivalently reflect the factors in the binomial polynomial of even degree in (8). It suffices to check \(0\le b<M\).

For fixed b, compute the value at \(t=p-1\). It is also the value for all \(t\ge p-1\). If its difference from −1 has order \(w<p\), (6) leaves just \(t=w-1\), and only when t is even. If that test or the stationary test is undecided, increase p. In [the wide-gap check](wide_test.py) the first precision is 16 and the final precision is \(2r-1\). All 32,512 lower words for r from 9 through 15 were excluded. Eight required more digits. The closest of those was \(r=15,b=4419,t=2\), which cancelled through 21 digits. The [record](../../receipt-archives/2026-12-22-room-a-stripes/wide.json) includes 240 direct binomial comparisons. These conclusions for r = 9 through 15 concern **only** \(q\ge 2J+r-1\).

## 6. At most a reflected pair per sufficiently wide gap

Now let \(r\ge16\) and \(t\ge6\). We prove a bound independent of the preceding computation, using (7) and the ordinary sizes of consecutive binomial sums. Work on the lower half, \(b=M-s,\ 1\le s\le M\). Then
\[
 W=-M L=1+\sum_{j=1}^{s-1}\frac{2M^2}{M^2-j^2},
 \qquad z\equiv W S^2\bmod2^{2r-1}. \tag{9}
\]

### The first seven bits

Modulo 16, W is 9 if \(s>M/2\) and 1 otherwise. Only \(j=M/2\) can change it, by \(8/3\). Also \(v\binom Ji=r-v(i)\) for \(0<i<J\). Thus \(S\equiv1\bmod8\) if \(b<M/2\), and \(S\equiv5\bmod8\) otherwise, from \(i=J/4\). So \(z\equiv9\bmod16\) throughout the lower half.

Since \(t\ge6\), the last product of (5) is invisible through seven bits. At four bits the test is \(z E_4(x)\equiv1\bmod16\), or \(z\equiv(-1)^{l_4}\binom7{l_4}\). The only solution is \(l_4=1\). Hence \(1/8<x<1/4\). The endpoints are excluded since \(S/2^J\) is in lowest terms. In passing, this also excludes \(t=0\) in the wide range for these r. There \(E_2(x)=1\) on the lower half since \(x<1/2\), while \(z\equiv1\bmod4\), contrary to (6) with t = 0.

Think of x as \(\Pr(X\le M-s)\) for X a sum of J independent fair bits. The variance is \(J/4\). By symmetry \(2s^2x\le J/4\), so \(s<\sqrt J\). Each distance \(1\le j<s\) then has order at most \(\lfloor(r-1)/2\rfloor\). In (9), W is one modulo 128. Each difference from \(S_*=S_{M-1}(J)\) costs at least \(r-\lfloor(r-1)/2\rfloor\) bits, because the intervening binomial indices are \(M-j\). Squaring gains one more. Thus \(z\equiv S_*^2\bmod128\).

By symmetry \(S_*=2^{J-1}-\binom{J-1}{M-1}\). In the product \(\prod_{i=1}^{M-1}(1-J/i)\) only multiples of \(2^{r-6}\) contribute modulo 128. Squaring removes the sign. This gives \(z\equiv\binom{63}{31}^2\equiv73\bmod128\). At seven bits the only matching index is \(l_7=11\). In particular
\[
 \frac{11}{64}<x<\frac{12}{64} . \tag{10}
\]
[MiddleSpacing](MiddleSpacing.lean) checks both finite lookup implications and the central residue.

### Spacing near the middle

Write \(p_j=\binom J{M-j}/2^J\). We have
\[
 p_0>0.79/\sqrt J,\qquad
 p_j\ge p_0(1-j^2/M).
\]
For the first, \(Jp_0^2\) increases on the even numbers, by the consecutive central coefficient ratio. Check J = 32 directly. For the second, \(p_j-p_{j+1}=p_j(2j+1)/(M+j+1)\le p_0(2j+1)/M\) and sum. [Integer inequalities in Lean](MiddleSpacing.lean).

In fact \(s\le\lceil\sqrt J/2\rceil\). Otherwise, with \(u=\lceil\sqrt J/2\rceil\) and \(v=u+1/2\),
\[
 1/2-x\ge p_0/2+\sum_{j=1}^u p_j
 \ge p_0 v\left(1+\frac1{12M}-\frac{v^2}{3M}\right)
 \ge p_0\frac{5\sqrt J}{12}>\frac{21}{64}.
\]
For the third inequality the cubic is increasing up to \(v=\sqrt M\). Our v is between \(\sqrt J/2\) and \(\sqrt M\) at these sizes. This contradicts (10).

Take \(p=\lfloor r/2\rfloor+3\). Now every \(j<s\) has \(v_2(j)\le\lfloor(r-3)/2\rfloor\). The same reasoning in (9) therefore gives \(z\equiv S_*^2\bmod2^p\) for **every** remaining lower candidate.

Suppose two of them were \(b_1<b_2=M-s_2\). Their top blocks \(N=2^{q+t} z\) in (5) agree modulo \(2^{q+t+p}\). For \(c_i=2^g S_{b_i}(J)+b_i-J\), both \(\binom{N_i+c_i}{2^q}/2^t\) are −1 modulo \(2^p\). This forces
\[
 c_2-c_1 < 2^{q-p+1}. \tag{11}
\]
To see this, replace one high block by the other using Vandermonde. With N fixed, the order of the increment of \(\binom{N+c}{2^q}\) from \(c-1\) to c is \(q+t-v_2(c)\), using the binomial ratio. Between any two endpoints the greatest order of a positive integer is attained once. Crossing a multiple of \(2^{q-p+1}\) would make the corresponding difference visible modulo \(2^{t+p}\). This proves (11). [BinomialPrefix](BinomialPrefix.lean) · [SameFraction](SameFraction.lean).

But \(s_2<\sqrt J/2\), since the other candidate is at least one step farther from the middle. Thus \(p_{s_2}>0.395/\sqrt J>2^{1-p}\). Just the last added binomial coefficient violates (11). [at_most_one](MiddleSpacing.lean) checks this contradiction with its explicit high-block, position and width hypotheses. This proves the stated bound of one lower word and its reflection. It does not assert either word passes the deeper tests.

## Unresolved

The estimates still permit closer gaps for \(r\ge9\) and some wide gaps for \(r\ge16\). The most direct open cases in (8) include \(t=2,4\), where the correction can be visible before the seventh digit. The real-spacing argument applies at \(t\ge6\). A first failure with four or more one-bits has additional poles and is outside this reduction. The bridge from the moment index to these tests and the computations remains outside Lean.
