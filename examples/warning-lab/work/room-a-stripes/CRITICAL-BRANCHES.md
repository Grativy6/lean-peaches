# Does the ordinary percentage converge?

> **Open argument.** The proposed extension in this note is outside the checked theorem inventory.

## About this study

22 December 2026 · Hearthline, Room A, under Chris Pang’s local stripe assignment. [Frequency](FREQUENCY.md) · [First representatives](NATURAL-TAIL.md) · [Map](MAP.md).

**Research argument for review.** This note aims to prove the existence of the ordinary density and identify it with the fair-bit probability. This is a written proof attempt. The two Lean replays do not certify its infinite-series or measure steps. The numerical enclosure for the fair-bit probability is independent of the argument here.

A later loss needs either a new opportunity or a continuing branch. The [first-representative argument](NATURAL-TAIL.md) controls the new opportunities, including those that begin at very large addresses. A continuing branch would give a simultaneous zero of a function and its address derivative. Why should those be rare? A positive proportion of them would force the function to vanish twice along a moving curve. Near a carefully chosen integer j, the term with denominator x − j leaves a coefficient too large for a double zero. We test a **finite Taylor polynomial** there. Convergence on an open ball around the curve would be an unjustified assumption.

Write \(L(a,d;y)\) for the [moment index](PARITY.md) at address \(a\bmod 2^d\) and allowance y. We aim to show
\[
 \Pr_y\{\exists\,0\le a<2^D:\ L(a,D;y)\ge3\}\longrightarrow0 . \tag{A}
\]
Probability is normalized Haar measure on \(\mathbb Z_2\), equivalently independent fair bits. We use \(v=v_2,\ v(0)=+\infty\). All logs are base two.

## 1. What could persist?

Use \(w_j(y)=(-2)^j\binom yj\). Its order is at least j by continuity from natural numbers. At each fixed disk the moment formula extends to binary integers y. Use \(c_0=w_a(y)\) and
\[
 c_h=(-1)^{h-1}2^{hd}\sum_{j\not\equiv a\bmod 2^d}
             w_j(y)/(a-j)^h,\qquad h\ge1 ,
\]
with \(j\ge0\). Each summand has order at least \(j+h\). The minimum order is at most \(d\rho(a)\), where \(\rho\) counts one-bits. Indeed, modulo one power beyond that bound the finite list of relevant moments is locally constant in y and agrees with the list at some natural allowance. Use the [address bounds](PARITY.md) there. This also transfers the largest minimizing index L, the balance inequality \(L_0+L_1\le L+1\), and positivity of the right index after depth six. Thus all finite tests here use finitely many bits.

For \(a\ge1,\ r=\lfloor\log a\rfloor\), set \(H_a(y)=\sum_{j\ne a}w_j(y)/(a-j)\), with the same nonnegative indices. For \(d\ge6\),
\[
 L(a,d;y)\ge2\quad\Rightarrow\quad
 v(w_a(y))\ge2d-2r,\qquad v(H_a(y))\ge d-2r . \tag{B}
\]
In fact the contribution at any minimizing power at least two costs at least \(2d-2r\), using \(j-2v(a-j)\ge-2r\) and the positive slope. The linear moment costs at least as much. The omitted internal terms of \(H_a\) start at \(a+2^d\), each of order at least \(j/2\). At \(a=0\) the index is zero.

Call a parent with L = 2 and left index zero a seed. Its address satisfies \(a\le(d+1)\rho(a)\). By (B) and the [large-address bound](FREQUENCY.md), the probability of any seed with \(2^r\le a<2^{r+1}\) is at most \(2r\,2^{-6r}\) for \(r\ge16\), summed over all depths. For each fixed a, (B) rules out arbitrarily late seeds unless \(w_a(y)=0\), a finite set. The summable bound therefore leaves only finitely many seeds for almost every y.

After the last seed and depth six, a child of index at least three requires a parent of index at least three. Consequently arbitrarily deep such nodes would give one infinite path of such nodes from some finite level, by finite branching. Write x for the binary address of the path. It cannot be a natural number for almost every y, again by (B) and \(w_a(y)\ne0\).

## 2. The path forces two equations

For almost every y, every persistent path x has, for some integer C,
\[
 q_j=v(x-j)\le C+20(1+\lceil\log(j+1)\rceil)^2\quad(j\ge0). \tag{C}
\]
Indeed, taking \(d=20(r+1)^2\), any path already persisting at that depth with prefix \(a\in[2^r,2^{r+1})\) satisfies \(v(H_a(y))\ge d-2r>r+14r^2\). The same [polynomial cover](FREQUENCY.md) at precision \(d-2r\) gives the same summable \(2r\,2^{-6r}\) bound for this block. Almost surely only finitely many blocks qualify. For all other sufficiently large j, congruence to j through this many bits is impossible. The remaining denominators are nonzero and can be absorbed in C.

For any x satisfying (C), define
\[
 H(x,y)=\sum_{j\ge0}w_j(y)/(x-j),\qquad
 H_x(x,y)=-\sum_{j\ge0}w_j(y)/(x-j)^2 .
\]
On our path both must vanish. Indeed, with \(a=x\bmod 2^d\), the outside indices have \(v(a-j)=q_j\). A minimizing power at least three costs at least \(3d+\inf_j(j-3q_j)=3d-O_C(1)\). After removing \(2^d,2^{2d}\) respectively from the first two moments their orders tend to infinity. The unscaled sums converge to \(H,H_x\) by the uniform tail bounds \(j-2q_j\to\infty\) and eventual inclusion of each fixed j. Thus
\[
 H(x,y)=H_x(x,y)=0 . \tag{D}
\]

For \(x=-1\), \(H(-1,0)=-1\) and \(H_x(-1,1)=-1/2\). The first function of y is therefore nonzero as a series on the even disk, the second on the odd disk. Both series are restricted on their respective parity disks, by the coefficient estimate below. The simultaneous zeros there have measure zero by the finite-degree argument in [section 2 of the preceding note](NATURAL-TAIL.md). This check matters because \(H(-1,1)=0\). In the rest of the proof take \(x\ne-1\), increasing C to impose \(v(x+1)\le C\). Discard rational y, a countable set.

## 3. Passing from many critical points to a curve

We detail the regularity needed here. The set of x at fixed C is closed. The Taylor estimates and accumulation arguments of [sections 3–5](NATURAL-TAIL.md) apply with (C) in place of the earlier bound. In the coefficient of \(X^aY^b\) of the formal expansion J of H at \((x,y)\), term i has order at least
\[
 \lfloor i/2\rfloor-b-(a+1)q_i . \tag{E}
\]
For every fixed order, the linear term in i still dominates any fixed multiple of \(\log^2(i+2)\). In the remainder estimate, \(q_i\ge h\) now implies \(i\ge 2^{c\sqrt h}\) for large h and an absolute \(c>0\), which is enough. In the line argument the number of possible denominator orders through \((2N+1)^2\) is \(O_C(\log^2 N)\), leaving \(O_C(\log^4 N)<N\) possible ties for large N. No convergence of the full series J in X is used.

Suppose the projection onto y of (D) has positive measure. For irrational y the formal series \(J(X,0)\) is nonzero by the line argument at slope zero, since its intercept y is irrational. Thus the first nonzero x derivative has finite order \(u\ge2\). On a small patch with u fixed apply the implicit argument of [section 4](NATURAL-TAIL.md), interchanging x and y and using \(P=\partial_x^{u-1} H\). The zero set of this multiplicity in the patch is a Lipschitz graph \(x=f(y)\) over its projection. Its increments have Taylor expansions to every fixed order on this set. The linear term is \(f'=-P_y/P_x\).

Here and below such patches can be taken compact before discarding countable exceptions. Use fixed C, vanishing of the lower derivatives, fixed finite valuation of the first nonzero derivative, and closed binary balls small enough for the first-order estimate. There are countably many choices. The expansions and the stated derivative ratios are continuous on each such patch. A nonzero analytic series on a parity disk has finitely many zeros by the degree argument above.

At accumulation points on this graph, H and \(H_x\) vanish formally along the graph by Taylor expansion. If \(f'=0\) on a positive-measure subset, at an accumulation point in that subset \(P_y\) also vanishes formally there. Formal differentiation of P gives a constant formal f, forcing \(J(0,Y)=0\). But \(H(x,0)=1/x\) and \(H(x,1)=-(x+1)/(x(x-1))\) are nonzero. Analytic translation on the respective parity disk precludes this.

Thus there is a positive-measure piece with fixed finite \(v(f')\). On a sufficiently small ball the linear term dominates every nontrivial difference by the uniform second-order remainder. Consequently f scales distances by a fixed positive factor there. Its image has positive measure, for otherwise small ball covers of the image would pull back to covers of arbitrarily small measure. Invert the graph on this piece, writing \(y=g(x)\). The Taylor increments invert order by order since the linear coefficient is nonzero, or one can apply the implicit argument with \(P_y\ne0\).

At all but countably many of these x the formal increment \(G(T)\) of g has \(\lambda=G'(0)\ne0\) and
\[
 J(T,G(T))=J_x(T,G(T))=J_y(T,G(T))=0 . \tag{F}
\]
The first two identities follow by accumulation and the third by formal differentiation of the first. Subscripts on J denote formal derivatives. On any positive-measure subset of fixed rational slope \(\lambda\), the same argument applied to \(P_x+\lambda P_y\) yields \(G(T)=\lambda T\) at a nonisolated point of that subset. We next rule this out.

## 4. A rational line cannot carry both zeros

Suppose (F) holds with \(G(T)=\lambda T\), \(\lambda\) rational. By the [line argument](NATURAL-TAIL.md), \(\beta=y-\lambda x\) is rational. Put \(\alpha_i=\beta+\lambda i\). For large q take
\[
 i_0=x\bmod 2^q,\qquad i_1=i_0+2^q .
\]
For all sufficiently large q **both** \(w_{i_b}(\alpha_{i_b})\) must vanish. Indeed, if either survived along a subsequence, take \(N=\lceil 2^{4q/3}\rceil\) there. The surviving index is \(<2N^{3/4}\) and its denominator order is at least q. The proof in section 5 of the preceding note applies verbatim with this candidate and all zero numerators deleted. For clarity, for near poles \(q_i>c\ge\max(1,-v(\lambda))\) the coefficient at n from i equals
\[
 (-1)^n w_i(\alpha_i)/(x-i)^{n+1}
\]
up to order \(-c(n+1)\) or better. The other poles stay at or above that error threshold. Surviving numerator orders are \(i+O(\log N)\) through \(i\le(2N+1)^2\), by clearing the fixed denominators. Larger i cannot compete by (C). For \(N\le n\le2N\) a minimizing pole has \(q_i>\frac12\log N\) by the candidate. The indices at fixed such order are separated by \(>\sqrt N\), so there is a unique best one at that order. Distinct orders can tie only \(O_C(\log^4 N)\) times. At some n the coefficient cannot vanish.

It follows that \(\alpha_{i_0},\alpha_{i_1}\) are integers in the respective intervals \([0,i_b-1]\) for every sufficiently large q. Their difference \(\lambda 2^q\) is integral. Fix one such q. Then \(\alpha_i\) is integral for every \(i\equiv x\bmod 2^q\), and belongs to \([0,i-1]\) for all sufficiently large such i by the real affine inequalities along the unbounded sequence of representatives. Increase c so that every \(q_i>c\) has this property.

Apply the coefficient argument instead to \(J_y(T,\lambda T)\). The derivative polynomials \(w'_i(y+Y)\) still have integral coefficients. At each near pole the numerator is now **nonzero**, of order
\[
 v(w'_i(\alpha_i))=i-v\left(i\binom{i-1}{\alpha_i}\right)
                 =i+O(\log(i+1)).
\]
This follows by deleting the unique zero factor. The binomial order is bounded by the number of binary digits by counting multiples of each power of two. There is a near candidate at every large q, and all the same separation and tie estimates apply. Some coefficient of \(J_y(T,\lambda T)\) is nonzero, contradicting (F).

Rational slopes are countable. Hence on a positive-measure set of addresses as in section 3 the derivative of g must be irrational almost everywhere.

## 5. Choosing the two blocks of bits

Refine the graph once more. The vertical series is analytic on its parity disk and nonzero. Let its multiplicity at the point be r, necessarily at least two by (F). On a positive-measure subset E take r and \(v(A)\) fixed, where
\[
 P=\partial_y^{r-1} H,\qquad A=P_y(x,y)\ne0 .
\]
Here P is a new choice of implicit equation. Delete isolated points of this subset. By accumulation \(J_P(T,G(T))=0\) as well. All the identities concern formal Taylor coefficients. E is measurable since each restriction uses continuous data on the patches, countably many choices and removal of at most countably many exceptional points.

Here is a digit fact used only on this graph. For fixed positive integer c and Haar measure restricted to E, the pair of ordinary real fractions
\[
 \left(\frac{x\bmod 2^{q+1}}{2^{q+1}},
       \frac{g(x)\bmod 2^{q-c}}{2^{q-c}}\right)
\]
tends in distribution to uniform area on the square, scaled by the measure of E. Indeed a nonconstant Fourier mode \((a,b)\in\mathbb Z^2\) evaluates the character of
\(R(x)=ax+2^{c+1} b g(x)\) modulo \(2^{q+1}\). Its derivative is nonzero almost everywhere because \(g'\) is irrational there. Partition E by the finite order \(\ell=v(R'(x))\). On each fixed piece translate by \(2^{q-\ell}\). Its symmetric difference with the translate tends to zero in measure, by approximation by finite unions of binary balls. Where both points belong to the piece the character changes sign for large q, since the change in R has order exactly q by the Taylor estimate. Thus the integral tends to zero on this piece. Sum first over finitely many orders and bound the rest by their measure. Approximating interval indicators above and below by continuous periodic functions and then trigonometric polynomials gives the asserted rectangle probabilities.

Fix a sufficiently large positive integer e depending only on C, r and \(v(A)\), as specified in section 6. Set \(c=e+5\). Choose a fixed \(B>c+3\) so large that \(\Pr(E)2^{-B-3}>2^{-2B}\) and \(B\ge16\). For arbitrarily large q choose \(x\in E,\ y=g(x)\) satisfying
\[
 \begin{aligned}
  &x\bmod 2^{q+1}=2^q+j,\qquad 2^{q-B-1}\le j<2^{q-B},\\
  &y\bmod 2^{q-c}\ \ge 2^{q-c-1},\\
  &q_i<q+2B+\lfloor i/2^q\rfloor\quad (i\ge2^q).
 \end{aligned}\tag{G}
\]
The first two conditions select mass tending to \(\Pr(E)2^{-B-3}\). The excluded mass from the last condition is at most
\(\sum_{i\ge2^q}2^{-q-2B-\lfloor i/2^q\rfloor}=2^{-2B}\).
Thus \(q_j=q\), while for \(0\le i<j\),
\[
 q_i<q-B,\qquad v(y-i)<q-c.
\]

## 6. The calculation with finite Taylor polynomials

Let \(n=\lfloor3j/4\rfloor\). Work through degree n only, in \(\mathbb Q_2[T]/(T^{n+1})\). All increments have zero constant term. For weights t and l put
\[
 V_t(f)=\min_{a\le n}\big(v(f_a)+at\big),\qquad
 V_{t,l}(F)=\min_{a+b\le n}\big(v(F_{ab})+at+bl\big)
\]
for series in T and in \(T,Y\) respectively. Use
\[
 t'=q-5,\qquad l'=t'-e=q-c,\qquad t=q-1,\qquad l=t-e .
\]
Product order is at least the sum of orders. If \(V_t(Z)\ge l\), substitution \(Y=Z(T)\) cannot lower the displayed bivariate bound. For a difference between two such substitutions each factor of \(Z-Z'\) replaces one occurrence of Y, gaining \(V_t(Z-Z')-l\). All assertions follow by the monomial expansion, and total degrees above n cannot affect the result.

Split J and \(J_P\) into the sums over \(i<j\) and \(i\ge j\), denoted by subscripts b and s respectively. All constants implicit in the estimates below are uniform for the selected points as q grows.

### The part before j

For \(P=\partial_y^p H,\ p=r-1\), (E) gives the lower bound
\[
 \lfloor i/2\rfloor-b-p-(a+1)q_i
\]
for the coefficient of \(T^aY^b\) contributed by i. The same bound with \(p=0\) works for J. Since \(q_i<t'\) for \(i<j\), the weighted orders at \((t',l')\) are bounded below by
- \(t'-M\) when \(a\ge1\),
- \(2l'-M\) when \(a=0,\ b\ge2\),
- \(-M\) in all cases.

One can use \(M=3+p+\sup_i(2[C+20(1+\lceil\log(i+1)\rceil)^2]-\lfloor i/2\rfloor)\), which is finite. These estimates hold also with \(t,l\) replacing \(t',l'\). Choose \(e>M+|v(A)|+2\). Thus, except for the constant and the pure linear term in Y, the orders for the first part of \(J_P\) exceed \(v(A)+l'\), or \(v(A)+l\) respectively, for large q. Its linear coefficient differs from A by order tending to infinity by (E) and (C).

Put \(D=(J_P)_{\rm b}\). Solve \(D(T,G_0)=D(0,0)\) in the truncated ring, with \(G_0(0)=0,\ V_{t'}(G_0)\ge l'\). Indeed
\[
 Z\longmapsto Z-A^{-1}(D(T,Z)-D(0,0))
\]
preserves this closed ball of zero-constant increments and raises the order of every difference by at least one. The linear term cancels up to the error just bounded. The ball is complete coefficientwise. Subtracting the constant here is essential. In particular \(V_t(G_0)\ge l\) since every power has degree at least one.

### From j onwards

At weights \((t,l)\), both tails have order at least \(j/4-O_r(q)\). Every index strictly beyond j separately gives order at least \(2j/5\) for large q. Here is a verification.

* At i = j, the numerator \(w_j(y+Y)\) has weighted order at least j. In its falling product each constant \(y-i,\ i<j\), has order less than \(l'\). No selected Y can reduce the order. Differentiating p times removes at most p factors costing at most pq. The denominator costs at most \(q+n\) since \(q-t=1\).
* For \(i>j,\ q_i<q\), use (E) with derivative cost p. Since \(q_i\le t\), the weighted order is at least \(\lfloor i/2\rfloor-p-q_i\).
* For \(i>j,\ q_i\ge q\) we have \(i\ge j+2^q\). The denominator costs at most
\[
 q_i+n(q_i-t)\le q+2B+i/2^q+n(1+2B+i/2^q).
\]
Dividing by i, the right side is at most \((q+2B+1)/2^q+(3/4)2^{-B}(2+2B)\), less than \(1/16\) for large q. The numerator provides at least \(\lfloor i/2\rfloor-p\).

The full \(J_P\) has constant zero. Its tail bound gives the same contraction at \((t,l)\) for \(Z\mapsto Z-A^{-1}J_P(T,Z)\). The solution is G through n, by uniqueness of the formal recursion from the nonzero Y coefficient. At \(G_0\) the full residual equals \((J_P)_{\rm s}(T,G_0)-(J_P)_{\rm s}(0,0)\). Applying the contraction there yields
\[
 V_t(G-G_0)\ge j/4-O_r(q)-v(A).
\]
Since both J and \(J_y\) vanish at G by (F), the constant and linear terms in the change from G to \(G_0\) disappear. Every remaining term gains at least twice \(V_t(G-G_0)-l\). Therefore
\[
 V_t(J(T,G_0))\ \ge\ -M+2\big(V_t(G-G_0)-l\big)>j/3 .\tag{H}
\]

### One coefficient contradicts the bound

Look at the coefficient of \(T^n\), including the weight nt. The part before j contributes at order at least \((t-t')n-M=4n-M\) by the stronger bound at \(t'\). All indices greater than j contribute at order at least \(2j/5\).

For the one remaining index put \(W(T)=w_j(y+G_0(T))\bmod T^{n+1}\), evaluated below using its representative of degree at most n. The coefficient from j equals
\[
 \frac{(-1)^n}{(x-j)^{n+1}}W(j-x).
\]
This is just the geometric expansion through n. Its numerator has order precisely \(v(w_j(y))\). Indeed every nonconstant term in the product for W replaces at least one constant of order \(<l'\) by an increment of weighted order at least \(l'\). Truncation and evaluation at \(v(j-x)=q>t'\) preserve the strict inequality. There are no zero factors, and
\(j\le v(w_j(y))\le j+q\) by counting multiples of powers of two among the j consecutive factors, all of order below q.

Hence the weighted coefficient from j has order
\[
 v(w_j(y))-(n+1)q+nt\ \le\ j-n<j/3
\]
for large q. No other term can cancel it. This contradicts (H) and rules out positive measure for the projection of (D).

## 7. Returning to actual allowances

Steps 1–6 rule out arbitrarily deep nodes of index at least three for almost every y. Taking the decreasing unions of events over depths at least D proves (A). No quantitative rate is used.

For a finite natural allowance let \(Z_D\) be the event of a loss at some depth at least D. By [later_gate](FutureLoss.lean) it implies a high index at D or a seed at depth at least D. The first event uses finitely many bits, so its ordinary density equals its fair-bit mass. For the second, fix \(R\ge16\).

* For the finitely many addresses \(0<a<2^R\), (B) bounds the event by \(v(w_a(y))\ge 2D-2R\). These are periodic tests with masses tending to zero, since each limiting zero set is finite.
* For \(2^R\le a<2^{m/2}\), where \(2^{m-1}<X\le2^m\), the [class count](NATURAL-TAIL.md) bounds the proportion among \(0\le k<X\) by \(\sum_{r\ge R}2r\,2^{-6r}+o(1)\). The error counts the first member of each class separately.
* For \(2^{m/2}\le a\le k<X\), assertion (1) of the [same note](NATURAL-TAIL.md) gives \(o(1)\). A seed for a natural k always has \(a\le k\).

First take the upper limit in X, then let D grow, then R. The ordinary upper density of \(Z_D\) tends to zero. For each fixed D the earlier loss event has ordinary density \(p_D\). The [finite counting theorem](ROOT-LAW.md) identifies having any split loss with missing distinct roots at that allowance. Thus the proposed conclusion is
\[
 \lim_{X\to\infty}\frac{\#\{0\le k<X:R(k)<k\}}{X}
    =\lim_{D\to\infty}p_D=p_* .
\]

The very same tail control would give a natural density for **each fixed total deficit**, by counting the exact loss on a finite tree before letting its depth increase. It would also give convergence of the entire discrete distribution in total variation, since a deeper loss is the only way the truncated and actual counts can disagree. This does not justify exchanging unbounded moments.

## Unresolved

The key review points are the treatment of non-open address sets, the simultaneous choice of bits on a projected set, and the two different weights in the truncated ring. No kernel replay establishes this density proof or the first-representative argument. The finite checks do not bound the rate of convergence in (A).
