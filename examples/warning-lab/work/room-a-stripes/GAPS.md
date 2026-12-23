# A long gap and the central row

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Parity argument](FLOW.md) · [Previous three-bit study](THREE.md) · [Lean inventory](GapAudit.lean) · [Replay by both readers](../../receipt-archives/2026-12-22-room-a-stripes/GapAudit.json).

**A long enough run of zeros can be ruled out for the first harmful split, regardless of the number of lower one-bits.** Here is the simplest version to use. Let
\[
 a=2^q+A,\qquad 0\le A<2^q,\quad q\ge72,\quad
 m=\max(1,\lfloor\log_2(\max(A,1))\rfloor),\qquad
 X=\left\lfloor\frac{A}{256(m+1)^2}\right\rfloor .
\]
The displayed bits belong to the address a. The allowance k can have any length. Suppose a parent at that address has index three and left child of index zero.

* If \(q\ge A+2m\), that transition is impossible.
* If \(q\ge A-X\), then any such transition must lose **exactly two** degrees and send index two to the right. With a single high bit the only possible parent depth is \(2^{q-1}+q-1\).
* In fact, for \(A<65536\) the transition is impossible already when \(2q\ge A+3m+44\). This strengthening uses two finite row checks and an additional order comparison.

A split with indices \(3,0,2\) is harmless for the pair-only bound. The cases that matter for a first failure have indices \(3,0,1\) or \(3,0,4\). The former would lose three. The latter would let a four into the calculation. See section 6 for the distinction from the earlier first-transition bound.

**Evidence.** These are mixed results. The [Lean implication for a single high bit](Harmless.lean) treats \(m\ge24\). It assumes the explicit moment bounds and a local reduction described in section 1. The [odd-block version](HighBits.lean) takes the smaller central word as a hypothesis. The [room estimate](GapRoom.lean) and [transfer to a smaller row](GapReduction.lean) are checked in Lean. Written calculations below connect those results to the actual indices, sharpen the size threshold and cover the finite range. The largest example here is a conditional exclusion. No odd deficit is claimed.

**Later check on 22 December.** [The finite coefficient proof](BRIDGE.md) now derives Tests, Exact and DigitBridge directly from the labels and size conditions. [The weighted bound](SmallerCut.lean) reaches m = 16. For a single high bit and the odd upper-weight case, [WideGap](WideGap.lean) combines these proofs for every A ≥ 65,536. The stronger small-row test below is still external.

### More than one high bit

The method works also at an internal gap. Write \(a=A+T\) with \(T=2^q t\), t positive and odd. Let \(D=\lfloor\log_2 a\rfloor\). Keep \(q\ge72,\ 8D\le2^q\); in particular every terminal gap above qualifies. The first two conclusions above apply with the following qualifications for the second one.

When \(q\ge A-X\), no local loss of three is possible. If t has **odd** binary weight, the only possible result is the harmless split, at depth i determined by
\[
 2i+\rho(t)+1=T+2q ,
\]
where \(\rho\) counts the one-bits. If t has even binary weight, the remaining possibility of a transfer to four must have \(2i+\rho(t)=T+2q\). It is not known that such a transfer occurs. The finite improvement for \(A<65536\) tests only \(t=1\).

## 1. What the two cancellations require

Write \(v=v_2,\ v(0)=+\infty,\ w_j=(-2)^j\binom kj\) and
\[
 M_l(x,k)=\sum_{\substack{0\le j\le k\\j\ne x}}\frac{w_j}{(x-j)^l},
 \quad H_x=M_1(x,k),\quad V_x=M_2(x,k).
\]
Here x is an ordinary address. Suppose \(L(a,i)=3\) and \(L(a,i+1)=0\). The old [address estimate](PARITY.md) gives \(a\le k,\ a\le(i+1)(D+1)\). Since \(D\ge72\), this forces \(i>6D\), as checked in [ThreeGate](ThreeGate.lean).

Put \(C=v(w_a),\ \gamma=v(M_3(a,k)),\ \mu=3i+\gamma\). The two index labels give
\[
 \begin{array}{rcl}
 \mu &\le C\le&\mu+2,\\
 v(H_a)&\ge&C-i,\\
 v(V_a)&\ge&\max(i+\gamma,C-2i-1).
 \end{array}\tag{1}
\]
The third moment is nonzero. The [Lean hypotheses](CenterTurn.lean) are named Tests and Exact. Here and below the type Exact records nonvanishing as well as order. High admits zero explicitly.

For (1), the [moment formula](RETURN.md) identifies the index with the last power at the least order. At the parent the third coefficient therefore has the least order. At the left child the constant is strictly cheapest. The linear, quadratic and cubic terms at that child gain one, two and three powers respectively compared with the parent. For each of those comparisons the full sums above suffice. Indeed any omitted internal term other than a starts at \(a+2^i\) and costs at least \(j-3\lfloor\log_2 j\rfloor\) before scaling. This exceeds the parent and child minimum bounds \((i+1)(D+1)\), since \(i>6D\) and \(D\ge72\). Thus the parent minimum really is \(\mu\). Comparing each of the three terms with the constant at the left child gives (1). We also have \(\gamma\ge-3D\), by bounding every summand separately.

There is one further local fact needed for the conclusion on loss. If \(C=\mu+1\) and \(v(V_a)=i+\gamma\), the normalized parent reduction contains the sample product times \(Y(1+Y)\), where \(x=a+2^iY\). Indeed the internal sum has higher order, the first moment is above the minimum by (1), the second and third both survive, and all later powers are more expensive. The outside primitive factors reduce to one. Each sample factor on the left reduces to Y and each on the right to \(Y-1\). This proves the two divisibilities in the [DigitBridge](Harmless.lean) hypothesis. These were written steps in the earlier export. [DigitBridge](DigitBridge.lean) now proves the conclusion using finite coefficients.

## 2. A necessary test on a much smaller row

Suppose \(m<q,\ A+3m<2q\). The bounds on A, D, q and the exact order \(v(a-A)=q\) are collected in [Gap](MixedWinner.lean). For a nonnegative integer n with
\[
 n+2m\le q,\qquad A+n+3m\le2q ,
\]
the necessary test is
\[
 \boxed{\exists b<A:\quad 2^m\mid(k-b),\qquad 2^n\mid S_b(A).}\tag{2}
\]
Here \(S_b(A)=\sum_{j=0}^b\binom Aj\). This is [smaller_row](GapReduction.lean), using (1) and the third order.

Only index A has the distinguished denominator of order q. In \(V_a\) every other contribution costs at least \(-2m\). Below \(2^q\) use \(v(a-j)=v(A-j)\) for \(j\ne A\), bounded by m for \(j<A\) and by \(\lfloor\log_2 j\rfloor\) for \(j>A\). At \(j\ge2^q\) use \(8D\le2^q\) below a and the logarithm of j above it. Thus the A term cannot cost less than \(-2m\) or the quadratic estimate in (1) fails. In particular
\[
 v\binom kA\ge2q-A-2m\ge n+m .
\]
With \(b=k\bmod 2^{n+m}\) this forces \(b<A\). Otherwise subtraction of A could have no borrows at position \(n+m\) or above. [Borrow count](GapBorrow.lean).

Remove A from \(H_a\). That term has order at least \(q-2m\). For the others, replace k by b and a by A. The change from k to b costs at least \(n+m+j-\lfloor\log_2 j\rfloor\) for each positive weight before the denominator, by [Vandermonde](StripeCongruence.lean). The same gap estimates give order at least n after division. The displacement of the old denominators at \(j\le b\) costs at least \(q-2m\). Hence \(v(M_1(A,b))\ge n\). The [ordinary interpolation identity](CenterSquare.lean)
\[
 M_1(A,b)=\frac{(-1)^b S_b(A)}{A\binom{A-1}b}
\]
gives (2). This covers A = 0 as an impossibility too, since no b would qualify.

Taking \(n=A\) proves the first exclusion in the opening statement. The test would require \(2^A\mid S_b(A)\) for \(0<S_b(A)<2^A\).

## 3. Why only the center survives the size test

It remains to take \(q\ge A-X\). For \(A<48\) the first exclusion suffices. For \(A\ge48\), put \(g=A-2X-3m\). Then \(m<q,\ A+3m<2q\) and \(n=g\) works in (2). Any b with \(v(S_b(A))\ge g\) must have \(A=2b+1\).

* For \(m\ge24\), [forced_center](GapRoom.lean) uses the earlier short-interval and long-interval estimates with \(P=16(m+1)\) and \(M=2X+4m+1\). It allows odd rows by preserving the equal-cutoff case.
* For \(48\le A<65536\), \(X=0\) and \(g\ge33\). [Opposite traversals](../../receipt-archives/2026-12-22-room-a-stripes/paired-rows.json) checked all 1,073,708,504 cutoffs \(0\le b<\lfloor A/2\rfloor\). The test compares the order with the threshold **at its own row**. No off-center sum reached that threshold. The largest order encountered was 43 at \(A=33495,\ b=11767\). The complementary half follows from the sum \(2^A\). The center of an odd row is deliberately excluded.
* The following elementary estimate covers all \(m\ge16\), so it also fills the interval between the other two checks.

For the last step put \(p=m+1,\ N=2p\). If b were off-center, the smaller cutoff y and the other cutoff \(y+s=A-1-y\) would have \(s\ge1\) and both partial sums divisible by \(2^g\). The [short interval estimate](CentralDifference.lean) forces \(p(s+2)>g\). This follows by clearing the s consecutive binomial terms between the two cutoffs. After the first binomial coefficient is removed the resulting positive numerator is at most \(A^s\), and the removed coefficient costs at most \(\lfloor\log_2 A\rfloor\) binary factors.

For the long interval use a positive weight. The binomial theorem gives
\[
 S_y(A)(1+1/N)^{A-y}(1-1/N)^y<2^A .
\]
The weights decrease with the index and the terms after y are positive. By Bernoulli’s inequality, \((1+1/N)^N\ge2\) and \((1-1/N^2)^{N^2/2}\ge1/2\). Since \(A-2y=s+1\), the weight is at least two raised to
\[
 \left\lfloor\frac{s+1}{2p}\right\rfloor
 -\left\lceil\frac{y}{2p^2}\right\rceil
 \ \ge\ \frac{A}{4p^2}-\frac X{p^2}-4
 \ \ge\ 2X+3m .
\]
For the first step substitute \(s+1>g/p-1\) and \(y\le A/2\). For the second use \(X\le A/(256p^2)\) and \(61\cdot 2^m\ge256(m+1)^2(3m+4)\), true at 16 and preserved by doubling. This gives \(S_y(A)<2^g\), a contradiction.

In particular the remaining case has \(A=2b+1,\ 2^m\mid k-b\). The rest of the proof uses only these two properties of the smaller row.

## 4. An exact identity with the central row

Set \(z=2k+1,\ \delta=z-a,\ h=v(\delta)\). Unlike a, z lies beyond all the sample indices. Consider
\[
 W=\sum_{j\ne a}\frac{w_j}{(a-j)^2(z-j)}.
\]
Subtracting two terms of a geometric series **with the exact remainder** gives
\[
 \boxed{H_z=\frac{w_a}{\delta}+H_a-\delta V_a+\delta^2 W.}\tag{3}
\]
Here all the moments have allowance k. This is the [finite rational identity](CenterSquare.lean). The central row satisfies \(S_k(z)=2^{2k}\), so
\[
 v(H_z)=2k-\tau(k),\qquad \tau(n)=v\binom{2n}n=\rho(n).
\]
The last equality follows by counting the carries in doubling n. For \(k\ge16\) this order is strictly greater than C by [central_dominates](CentralCost.lean), using \(C\le a+\lfloor\log_2 k\rfloor\).

If \(h\le i\), (1) and (3) give
\[
 v(W)\ \ge\ i-h+\gamma .\tag{4}
\]
Indeed the first three terms on the right before the square have orders at least \(C-h,\ C-i,\ h+i+\gamma\), all at least \(h+i+\gamma\). This test is valid at **every** address with the indicated moment conditions. The new feature is that the mixed denominators can make one term uniquely cheapest. [Lean implication](CenterTurn.lean).

### The dangerous small denominator cancels

At an odd index \(j=2l+1\le k\), the exact identity
\[
 \binom{k}{2l+1}(2l+1)\binom{2l}{l}
 =\binom kl (k-l)\binom{k-l-1}{l}
\]
cancels the factor \(k-l\) against \(z-j=2(k-l)\). Consequently
\[
 v(w_j/(z-j))\ge j-1-\tau(l).
\]
If \(k\equiv l\bmod 2^s,\ l<2^s\), both binomials on the right are odd, so this is equality. For even j the denominator is odd. [PoleCost](PoleCost.lean) proves both the bound and equality in the aligned case. This is why it would be wrong to charge the full cost of \(z-j\) against the weight without first looking inside the binomial.

For the distinguished term \(j=A=2b+1\), we have \(b<2^m,\ 2^m\mid k-b\). Its order in W is exactly
\[
 \gamma_0=A-1-\tau(b)-2q < -3m .
\]
Every other term costs at least \(-3m\). For small indices combine the preceding bound with the same gaps used in section 2. For \(j>A\) below \(2^q\) use \(3\lfloor\log j\rfloor\le j+2\). The condition \(8D\le2^q\) controls all large indices through a, and beyond a the logarithmic bound applies again. [MixedWinner](MixedWinner.lean) checks these inequalities. Therefore \(v(W)=\gamma_0\).

### The central row is forced onto one side at one exact depth

If \(h\le D\), (4) gives \(v(W)\ge i-h-3D>0\), impossible. Hence \(h>D\ge q\) and \(v(z-A)=q\). The distinguished term now has the **same** order \(\gamma_0\) in \(M_3(a,k)\). All competing cubic terms have strictly higher order, so \(\gamma=\gamma_0\). [ForcedTurn](ForcedTurn.lean).

Equation (4) now forbids \(h<i\). If \(h>i\), then \(w_a/\delta\) has order \(C-h<C-i\). The other terms in (3) and \(H_z\) have order at least \(C-i\), by the left-child bounds in (1) and \(C\le3i+\gamma+2\). That would leave a unique minimum. We have proved \(h=i\).

## 5. What that turn permits

Since \(a\) is odd, put \(B=(a-1)/2=b+2^{q-1}t\). Then \(v(k-B)=i-1\). The same odd-index cancellation at a gives
\[
 C=a+i-1-\tau(B),\qquad
 \epsilon:=C-(3i+\gamma)=T+2q-2i-\rho(t)\in\{0,1,2\}.\tag{5}
\]
Here \(\tau(B)=\tau(b)+\tau(t)\) because the blocks have disjoint digits. [GapParity](GapParity.lean) verifies the window and [HighBits](HighBits.lean) proves the block sum.

If \(\epsilon>0\), the square term in (3) has order \(2i+\gamma\). The terms \(H_z,\ w_a/\delta,\ H_a\) have higher order. Thus \(v(V_a)=i+\gamma\) exactly. This also rules out \(\epsilon=2\) by the left quadratic bound in (1). With \(\epsilon=1\), the reduction described in section 1 has multiplicity \(I_R+1\) at the right digit, where \(I_R\) is the right sample count. Its child degree is at least \(I_R\) by positivity of the right index. The degree cannot be exactly \(I_R\) because [skip_one](NoSingle.lean) forbids the loss of exactly one from the multiplicity of a digit. The right index must be two. Balance gives a loss of exactly two. [Harmless](Harmless.lean).

For odd \(\rho(t)\), (5) forces \(\epsilon=1\). With just one high bit \(t=1\) the equation becomes \(i=2^{q-1}+q-1\). With even \(\rho(t)\) only \(\epsilon=0\) remains. There is still no immediate loss of three. Indeed \(z\equiv a+2^i\bmod 2^{i+1}\) from \(h=i\). A right child containing the central row at that width must have index at least two. To see this, write \(H=i+1\). If the index were one, the sum over external indices evaluated at z would have exact order \(\mu_R-H\le H(H-1)\). Expand about the child center as in [Mirror, section 6](MIRROR.md). The first positive moment is strictly cheaper than every subsequent moment, and the minimum order is bounded by \(H\rho(a+2^i)\le H^2\). All internal terms have index at least \(2^i\) and cost at least \(2^i-i-1\) by the odd-index bound. Meanwhile \(v(H_z)\ge k\ge2^{i-1}\). Both lower bounds exceed \(H(H-1)\) since \(i>6D\ge432\). The right index is thus two or four by balance and the no-single rule. This last even-weight observation is a written argument.

## 6. Which event should be sought?

In [Flow](FLOW.md) the first event of interest had an index of three and a zero left child. Some of these events do no harm to the bound of two per split. Instead take the earliest such event with **right index different from two**, if any. The earlier cap of three is still valid up to that event. At a harmless event the children have indices zero and two. In all other earlier transitions with parent at most three, either that parent is below three or both children are positive. Hence neither child can exceed three. This induction uses the same shallow checks as [Parity](PARITY.md). If there were no harmful event, every loss would be zero or two, so an odd total would be impossible.

The first harmful event must still have \(a\ge2^{72}\) by the same low-address exclusion in that calculation. The results here can therefore be used on it. In particular the highest bit q of such an address must satisfy
\[
 q < A-\left\lfloor\frac{A}{256(m+1)^2}\right\rfloor,\qquad A=a-2^q .
\]
This does not substitute a new event into the earlier three-one-bit proof without checking its hypotheses. The latter conclusion uses only the transfer at birth, the cap on the two-one-bit parent, and the two necessary orders, which apply also to this event.

## 7. A finer test on the remaining central candidate

There is a further restriction even for a block t with several one-bits. Use notation with both arguments visible. Put
\[
 R=M_1(A,b),\qquad V=M_2(A,b),\qquad
 \lambda=v(R)=A-1-\tau(b).
\]
We have \(v(k-b)=q-1\) and \(k-b=T/2+O_2(i-1)\), writing \(O_2(u)\) for an error of order at least u. The A term has an explicit approximation:
\[
 w_A(k)=-2R(k-b)(1+O_2(q-1-m)).
\]
Indeed the derivative of \(w_A\) at b is \(-2R\) by central symmetry, and every other factor of the falling product at b has order at most m. Removal of the A term from \(M_2(a,k)\) leaves \(V+O_2(q-3m)\). For the allowance change at positive j, use \(q-1+j-\lfloor\log j\rfloor-2v(a-j)\), at least \(q-3m\) by the same ranges as in section 2. For the denominator change on the remaining old indices, the difference of reciprocal squares has order at least \(q-3m\).

Thus the quadratic requirement in (1) forces
\[
 v(V-R/T)\ge\min(q-3m,\lambda-1-m).
\]
Both bounds exceed \(\lambda-q\), so
\[
 \boxed{q=\lambda-v(V),\qquad
 t\equiv 2^{-q}R/V\bmod 2^N,\qquad
 N=\min(2q-3m-\lambda,q-1-m).}\tag{6}
\]
An equality of rational units modulo \(2^N\) means their difference has order at least N. The first condition gives at most **one** possible gap position for this smaller central row. The second prescribes the next upper bits. With a single high bit, t must equal one.

### The bounded test through A = 65,535

For \(A<48\) the simple upper bound \(q<A+2m\) suffices when \(q\ge72\). At \(48\le A<65536\), the measured bound 43 allows n = 44 in (2) whenever \(2q\ge A+3m+44\). The other inequality \(q\ge44+2m\) follows from \(q\ge72\) for \(m\le14\) and from the assumed bound for \(m=15\). Thus b must be central. The remaining test is (6), with \(N\ge45\).

The [two computations](turn_control.py) compared the complete list of 32,767 odd A from 3 to 65,535. For 35 of them the only possible q was below 72. All 32,732 others failed the necessary congruence for t = 1. The closest match was \(A=38559,\ b=19279,\ q=38547\), where \(N=38500\). It agreed for 21 digits and failed on the next one. Computing 78 digits of this test was sufficient. [Record](../../receipt-archives/2026-12-22-room-a-stripes/turn-control.json).

For reproducibility, write \(R_b,V_b\) for R,V at \(A=2b+1\). Starting with \(R_0=V_0=1\), the first implementation uses
\[
 R_b=-2b R_{b-1}/(2b+1),\quad
 (2b+1)V_b=\frac{(-1)^{b+1}}{2b}+\frac{R_{b-1}}{2b+1}-2bV_{b-1}.
\]
To derive this, write \(F(x,b)=\sum_{j=0}^b w_j(b)/(x-j)\). Pascal’s formula gives \(F(x,b)=F(x,b-1)-2F(x-1,b-1)\). Multiplying each summand by x gives \(x F(x,b)=(-1)^b-2b F(x-1,b-1)\). Eliminate the adjacent terms to get
\[
 x F(x,b)=\frac{x-1-2b}{x-1}(-1)^b-\frac{4b(x-1-b)}{x-1}F(x-2,b-1).
\]
Evaluate at \(x=2b+1\) and differentiate once, using \(F'=-M_2\). The second implementation directly sums terms through index 111, or the end of the row if earlier. The denominator order is at most 15, so terms beyond this cutoff cost at least \(112-30=82\), above the chosen precision of 80. The two calculations agreed on every row. These recurrence and congruence checks are external to Lean.

## Unresolved

The new test eliminates a region of addresses. It does not give a larger global search depth. A smaller gap may still support a harmful event, and even upper binary weight can still allow a transfer to four at an internal gap. The stronger small-row exclusion uses executable checks. The [direct theorem](WideGap.lean) covers the intermediate range as well as larger rows for the stated odd upper-weight case.
