# What a finite tree can settle

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Compare the two trees](two-trees.html) · [First change anywhere in the tree](FORK.md) · [Proof map](MAP.md) · [Return](RETURN.md).

**The first changed label is at depth 48. The first changed label along 99 is at depth 50. The extra pair disappears at the split at depth 54.** The [comparison](FORK.md) separates a finite calculation for the whole early tree from Lean proofs of the fork, the counting rule and the exact final totals.

**The general result works in both directions.** A prescribed inspection depth has a uniform finite input bound for every allowance. Conversely, fixing any such view still permits arbitrarily large additional losses later, even if that inspection reaches the exact stopping depth for the chosen allowance. The proof uses only the relative indices and losses. The raw degrees already distinguish different allowances at depth zero.

## 1. Read only finitely many input bits

Let \(F_k(X)=k!\sum_{j=0}^k\binom Xj\). In the disk \(X=a+2^dY,\ 0\le a<2^d\), write u for the minimum coefficient order at two. Remove \(2^u\) and take the degree of the remaining polynomial modulo two. Call that degree M. Let I count the sample indices \(0\le j\le k\) with \(j\equiv a\bmod 2^d\). Write
\[
 L=M+1-I,\qquad \delta=M-M_l-M_r=1+L-L_l-L_r .
\]
The left child has address a and the right child has address \(a+2^d\). A loss at the parent is visible after reading both children. The [general finite theorem](FiniteCriterion.lean) identifies the sum of losses through a sufficient depth with k minus the number of distinct roots in \(\mathbb Z_2\).

Put \(e=\operatorname{tri}(D)=D(D+1)/2\). For **all** nonnegative k, [BudgetWords](BudgetWords.lean) and [BeyondView](BeyondView.lean) prove the following statements.

* The low e bits determine every L for \(d\le D\), every split loss for \(d<D\), and their total.
* To compute the total one may substitute \(b=k\bmod 2^e\) and use the degree-at-most-e interpolation polynomial \(P_e\) below with weights from b. Its raw degrees need not match the original ones.
* Fix k, a depth D, any number r of input bits and any h. There is a whole binary residue class matching those r bits and this entire view, whose members each lose **at least \(2h\) more** than k eventually. Apply the [unbounded construction](Unbounded.lean) inside the ending of width \(\max(e,r)\). This is the theorem `beyond_view`.
* In `beyond_horizon`, take D equal to the certified horizon of k itself. Then the extra losses in those other inputs must occur beyond that horizon. The stopping argument for k still works for k.

For \(D=9,\ e=45\), [first_nine](OddMoments.lean) gives agreement of the two examples at all 1,023 indices and 511 splits. The [independent control](../../receipt-archives/2026-12-22-room-a-stripes/window-control.json) found different raw degrees at all 1,023 addresses. The triangular bound is sufficient. The [46-bit test](FORK.md) shows how far it can be from sharp at larger depths.

## 2. Why the cutoff works

Let \(v=v_2,\ v(0)=+\infty\). At a fixed disk put
\[
 t_j=\min(d,v(a-j)),\qquad T_n=\sum_{j=0}^n t_j.
\]
Each linear factor \(X-j\) contributes order \(t_j\) and has reduced degree one exactly for a sample there. Restricting to a child increases the product order by at least the number of samples in that child. By [the sibling bound](OrderSplit.lean), its content increases by at most the parent degree less the sibling degree. Consequently \(u+d-T_k\) increases by at most \(1+L-L_{\rm sibling}\le d+1\). It starts at zero. The last inequality uses \(0\le L\le d\), which follows by induction from the split identity. [ContentBudget](ContentBudget.lean) proves
\[
 u+d\le T_k+\operatorname{tri}(d).
\]

Use the integer polynomial
\[
 P_n(X)=\sum_{j=0}^n w_j\!\!\prod_{\substack{0\le s\le n\\ s\ne j}}(X-s),
 \qquad w_j=(-2)^j\binom kj .
\]
Interpolation gives \(P_k=(-1)^kF_k\). The crucial direction is **backwards**, starting at the full polynomial. If the layer at \(n+1\) has order u, satisfies \(u+d\le T_{n+1}+e\) and \(n\ge e\), use
\[
 P_{n+1}=(X-n-1)P_n+w_{n+1}\prod_{s=0}^n(X-s).
\]
The last summand has order at least \(n+1+T_n\ge u+1\). Removing it preserves the normalized degree. Dividing by \(X-n-1\) subtracts the factor’s order from the content, and its reduced degree from both the degree and the sample count. Iterate to \(\min(k,e)\). If \(k<e\), append factors with zero weights to reach e. [ShortCut](ShortCut.lean) and [BudgetWords](BudgetWords.lean) verify the two operations.

Changing k by a multiple of \(2^e\) changes weight j for \(j\ge1\) by a multiple of \(2^{e+j-\lfloor\log_2j\rfloor}\). The omitted factor in that summand costs at most d and \(j-\lfloor\log_2j\rfloor\ge1\). Thus the change is above the minimum throughout the cut polynomial. [The input test](StripeCongruence.lean) makes this comparison coefficient by coefficient.

## 3. From two labels to the moment tests

This closes two previously explicit assumptions in the [long-gap argument](GAPS.md). Suppose \(d\ge4,\ k\ge16,\ a<2^d,\ L(a,d)=3,\ L(a,d+1)=0\). Take \(e=\operatorname{tri}(d+1)\). The zero on the left forces \(a\le\min(k,e)\), and \(e<2^d\). After shortening to \(n=\min(k,e)\), only a is sampled at either disk.

Let \(B(Y)=\prod_{j\le n,\ j\ne a}(a-j+2^dY)\). Its primitive reduction is constant. Write
\[
 M_\ell^{(n)}=\sum_{\substack{0\le j\le n\\ j\ne a}}w_j/(a-j)^\ell .
\]
Through degree three, the coefficients of \(P_n(a+2^dY)\) equal those of
\[
 B(Y)\bigl(w_a+2^dM_1^{(n)}Y-2^{2d}M_2^{(n)}Y^2+2^{3d}M_3^{(n)}Y^3\bigr).
\]
[MomentJet](MomentJet.lean) and [FirstMoments](FirstMoments.lean) use finite coefficient identities. With content orders u and s for the shortened polynomial and B, the bracketed coefficients have order at least \(u-s\). A coefficient there survives at that order exactly when the corresponding coefficient of the product survives at u. This follows successively from \(v(B_0)=s\) and \(v(B_j)>s\) for \(j>0\). See [MomentOrders](MomentOrders.lean).

One may replace these three moments by the **full** sums \(M_\ell=M_\ell^{(k)}\). Indeed \(u-s\le e\), and for an omitted \(j>e\) its scaled summand costs at least
\[
 j+\ell(d-v(a-j))\ge e+1,\qquad 1\le\ell\le3 .
\]
When \(v(a-j)>d\), use \(a<j\) and \(2^d+3(t-d)\le 2^t\le j\) at \(t=v(a-j)\). [MomentTail](MomentTail.lean) proves this bound.

Now let \(C=v(w_a)\). The third coefficient survives on the parent and the constant alone survives on the left. Comparing the extra powers gained on the left gives \(M_3\ne0\) and, with \(\gamma=v(M_3)\),
\[
 3d+\gamma\le C\le 3d+\gamma+2,\quad
 v(M_1)\ge C-d,\quad v(M_2)\ge\max(d+\gamma,C-2d-1).
\]
These are the [order tests](MomentTests.lean). When \(C=3d+\gamma+1\) and \(v(M_2)=d+\gamma\), the shortened reduction is \(Y^2+Y^3\). It already contains the left sample and an extra factor at each binary digit. [DigitTail](DigitTail.lean) restores every omitted factor with its digit contribution. [DigitBridge](DigitBridge.lean) proves both multiplicity bounds on the original polynomial. The joint result `Stripes.Moments.witnesses` has just the size, address and two index hypotheses above.

## 4. Consequences for parity

For \(a=A+2^q,\ 2^m\le A<2^{m+1},\ m\ge16,\ q\ge72\) and
\[
 q\ge A-\left\lfloor A/(256(m+1)^2)\right\rfloor ,
\]
the two indices 3 and 0 force \(2d+2=2^q+2q\), right index 2 and loss **exactly two**. [WideGap](WideGap.lean) now proves this directly. [TiltedRow](TiltedRow.lean) and [SmallerCut](SmallerCut.lean) supply the weighted estimate down to \(m=16\). For the internal gap \(a=A+2^qt\) with t odd and \(\tau(t)\) odd, assume also \(8\lfloor\log_2a\rfloor\le2^q\). Here \(\tau(t)=v_2\binom{2t}{t}\). The same right index and loss hold, with \(2d+\tau(t)+1=2^qt+2q\) and \(v_2(2k+1-a)=d\).

[DirectGap](DirectGap.lean) rules out the two indices entirely at \(q\ge A+2m\) for \(m\ge1,\ A<2^{m+1},\ q\ge72\). The stronger finite test for small A in [GAPS](GAPS.md) is separate.

An odd final deficit would require a first split with indices 3 and 0 and right index different from two, **assuming the three finite hypotheses** [LocalChecks](DegreeParity.lean). [OddLocation](OddLocation.lean) places it at \(d\ge1\,574\,122\,160\,956\,548\,404\,565\), with \(q\ge72,\ 0\le A<2^q\), strictly outside the two excluded gap ranges. Its two full moments must simultaneously satisfy \(v(M_1)\ge2d-3q\) and \(v(M_2)\ge d-3q\). [Both order inequalities](OddMoments.lean) themselves follow from the disk labels and size alone.

## Unresolved

The parity table remains an external computation. Shorter gaps, even upper binary weight in the internal-gap argument, and existence of an isolated additional pair remain open in Lean. The order comparison here covers the first three moments in the indicated case. It does not validate all higher-moment arguments or the numerical probability estimates. The exact input width at other endings remains open.
