# Ordinary allowances and very late losses

> **Open argument.** The proposed extension in this note is outside the checked theorem inventory.

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Frequency calculation](FREQUENCY.md) · [Map](MAP.md).

**Written argument for review.** This is a separate mathematical step. The finite computations and the Lean covering lemmas alone do not justify exchanging two limits. In particular the differentiability argument below has not been formalized.

Write \(p(X)=X^{-1}\#\{0\le k<X:\#\operatorname{places}(k)<k\}\) for positive integer X. The aim here is to put \(\liminf p\) and \(\limsup p\) inside the **same numerical interval** as in the [fair-bit calculation](FREQUENCY.md). That aim is weaker than proving convergence. The finite-depth lower bound supplies the left endpoint. We need to justify using the large-address upper bound despite the possible first member of each progression.

## 1. The extra representatives

Use \(v=v_2\), \(v(0)=+\infty\) and ordinary base-two logarithms. Let
\[
 w_j(y)=(-2)^j\binom yj,\qquad
 H_a(k)=\sum_{j\ge0,\ j\ne a}w_j(k)/(a-j).
\]
For a natural k this sum stops at k. By the [late loss test](FREQUENCY.md), a new occurrence with left child of index zero requires \(a\le k\) and, for \(2^r\le a<2^{r+1}\),
\[
 v(H_a(k))\ \ge\ T_r=\left\lceil 2^r/(r+1)\right\rceil-1-2r.
\]
The addresses below \(2^{16}\), the first 72 levels and their pending triples already have finite periodic covers. They cause no difficulty for the upper density.

For \(r\ge16\) the covering argument supplies at most \(4r\) classes of k modulo \(2^{7r+1}\) for each a. In a prefix of length X each class costs at most its weight times X, plus one. Choose m with \(2^{m-1}<X\le 2^m\). For \(a<2^{m/2}\) the sum of these extra ones is \(O(m2^{m/2})=o(X)\). The sum of the weights stays below \(2^{-90}\).

The point of the rest of this note is the following thinness assertion:
\[
 \#\{(a,k):2^{m/2}\le a\le k<2^m,\
              v(H_a(k))\ge 2^{m/2}/(m+1)-1-2m\}=o(2^m). \tag{1}
\]
The threshold follows directly from \(d\ge a/\rho(a)-1\), \(\rho(a)\le m\), and \(\alpha_a\ge-2m\) for the seed at address a. The displayed threshold divided by m tends to infinity. In the proof we use that it dominates every fixed power of m. The condition \(a\le k\) will matter at the end.

## 2. Keep the denominator costs under control

For an integer \(C\ge1\) call an address x regular at C if
\[
 v(x+1)\le C,\qquad v(x-j)\le C+2\lceil\log_2(j+1)\rceil\quad(j\ge0). \tag{2}
\]
For natural addresses only, omit the test \(j=x\), just as in H. For limits in the binary integers use every test. The latter set \(E_C\) is closed and excludes all nonnegative integers and −1.

Among \(0\le a<2^m\), at most \(O(2^{m-C})\) natural addresses violate (2), with an absolute implied constant. For \(j\ge 2^m\) the bound follows from \(0<j-a\le j\). For smaller j, a violation with \(a\ne j\) is a single residue class modulo a power of two no larger than \(2^m\), or impossible. Sum its weight using \(\sum_{j\ge0}(j+1)^{-2}<\infty\). The test at −1 has the same bound. Every a in the prefix is regular at C = m.

For fixed a in (1), the number of possible k is \(O(C+1)\) when a is regular at C. The same bound holds for the number of zeros in \(y\in\mathbb Z_2\) of
\[
 H(x,y)=\sum_{j\ge0}w_j(y)/(x-j), \quad x\in E_C .
\]
Here are details of both bounds.

On \(y=b+2Y,\ b=0,1\), every coefficient of \(w_j\) has order at least \(\lfloor j/2\rfloor\). In the product defining the binomial this follows from the even factors and the factors 2 on selected slopes. After division by \(x-j\), for \(j>64(C+1)\) every coefficient has order greater than C and the lower bound tends to infinity. Thus the series converges as a restricted power series in Y. The constant at b has value \(1/x\) or \(-(x+1)/(x(x-1))\), of order at most C. The same holds for the natural addresses in (1) once \(a>1\). After removing common order, the degree of the reduction on either parity class is at most \(B_C=64(C+1)\).

For a natural address and \(k<2^m\), use just the polynomial through \(j=2^m\), omitting a. Every subsequent weight is zero at k. The common order can rise by at most \(mB_C\) on m successive substitutions, since at each split the increase is bounded by the degree before the split. For (1) we have \(C\le m\), so the threshold eventually exceeds \(C+mB_C\). A qualifying word must retain positive degree. There are at most \(B_C\) such words per parity. This is precisely the argument of [ValueCover](ValueCover.lean) after clearing denominators. For a limit x the same argument applies to any finite number of distinct zeros, by truncating the convergent series to any desired precision and separating them at a fixed finite depth. Polynomial arguments with binary-integer coefficients use the same reduction modulo two.

Grouping the natural addresses by their least C, those with least C above a fixed bound contribute at most a constant times \(2^m\sum_{t>C}(t+1)2^{-t}\) pairs. If (1) fails, some **fixed** C therefore gives at least \(\eta 2^m\) distinct regular addresses with partners for infinitely many m, for a fixed \(\eta>0\).

## 3. The Taylor expansions needed on a closed set

No open ball in x is free of poles. We need expansions only between regular points. At \(x\in E_C,\ y\in\mathbb Z_2\), define a formal series \(J(X,Y)\) by expanding each \(w_j(y+Y)/(x-j+X)\) at zero and summing coefficientwise. For any fixed total degree t these sums converge uniformly. For \(x'=x+X,\ y'=y+Y\) with both addresses regular at C and \(h=\min(v(X),v(Y))\) large,
\[
 H(x',y')=J_{\le t}(X,Y)+O_2((t+1)h-O_{C,t}(1)), \tag{3}
\]
where \(O_2(u)\) means a term of order at least u. On the left a natural address is permitted, with its own term omitted. The same assertion applies to any fixed finite mixed derivative at limit addresses.

To verify (3), put \(q_j=v(x-j)\). The Y coefficient of degree l in \(w_j(y+Y)\) has order at least \(\lfloor j/2\rfloor-l\) and at least zero. The coefficient of \(X^iY^l\) therefore has order at least
\(\lfloor j/2\rfloor-l-(i+1)q_j\). For \(q_j<h\), all terms with \(i+l\ge t+1\) after substitution have order at least
\[
 (t+1)h+\lfloor j/2\rfloor-(t+1)-(t+2)q_j.
\]
The j-dependent part is bounded below uniformly by (2). For \(q_j\ge h\), (2) makes j at least exponential in h. Both the truncated terms and the value at \(x',y'\) then have more than the required order, using (2) at both addresses, including the case of an omitted value. Fixed formal derivatives merely add a fixed multiple of \(1+q_j\) to the possible cost. These estimates justify coefficientwise expansions and the finite-order remainder claims. They do not assert convergence of J on an open bidisk.

## 4. What holds away from a countable exceptional set

Fix C. Apart from a countable set of x in \(E_C\), the following holds for **every** zero y of \(H(x,\cdot)\). For some \(r\ge1\), a formal series \(g\in X\mathbb Q_2[[X]]\) and a unit U,
\[
 J(X,Y)=(Y-g(X))^r U(X,Y). \tag{4}
\]
Moreover, if \(\lambda=g'(0)\) is rational, \(g(X)=\lambda X\).

Here is the argument. Each vertical zero has finite multiplicity r because the series on its parity disk is convergent, nonzero and has only finitely many zeros. Let \(P=\partial_y^{r-1}H\). Then \(P(x,y)=0,\ P_y(x,y)\ne0\). In a sufficiently small patch of zeros of this same multiplicity, the projection to x is one-to-one and
\(v(y'-y)\ge v(x'-x)-B\) for a constant B. Indeed the first-order expansion of P has a remainder of order at least \(2h-O(1)\), the order of \(P_y\) is fixed on the patch, and \(P_x\) is bounded. If the y difference had much smaller order than the x difference, the nonzero term \(P_yY\) would dominate. Use countably many such patches, possible by the countable basis of binary balls.

At a nonisolated x of a patch, the formal implicit equation \(J_P(X,g(X))=0\) determines one g by recursion because the coefficient of Y is nonzero. The actual differences on the patch satisfy
\[
 Y=g_{\le t}(X)+O_2((t+1)v(X)-O_t(1))
\]
for every fixed t. To see this subtract the two evaluations of the degree-t polynomial for P. Their difference factors by \(Y-g_{\le t}(X)\), with quotient approaching \(P_y(x,y)\ne0\). Formula (3) and the patch bound give the claim. Each of \(H,\partial_y H,\ldots,\partial_y^{r-1}H\) vanishes on this patch. After substituting the formal g, every coefficient must vanish, since a first nonzero coefficient would dominate along a sequence of distinct approaching patch points. Expanding about \(Y=g(X)\) gives (4), with nonzero constant of U.

Within each patch, restrict in turn to the points with each fixed rational slope \(\lambda=-P_x/P_y\). At every accumulation point belonging to this subset the same argument applied to \(P_x+\lambda P_y\) gives a zero formal series after substitution. Differentiating the formal equation for P now gives \(g'(X)=\lambda\). This forces linearity in characteristic zero. The isolated points discarded from all patches and all these subsets are countable.

## 5. A formal line cannot disappear without cancelling its poles

Suppose \(J(T,\lambda T)=0\) with rational \(\lambda\). Put \(\beta=y-\lambda x\). We claim that necessarily \(\beta\) is rational and either \(0\le\lambda<1\), or \(\lambda=1,\ \beta<0\). The inequalities here are in the usual real order on the rationals.

Suppose otherwise. All sufficiently large j then have \(w_j(\beta+\lambda j)\ne0\). Indeed the only zeros are the integers from 0 to \(j-1\). Take \(c\ge1\) with \(v(\lambda)\ge-c\). For the coefficient of \(T^n\), terms with \(q_j\le c\) have order at least \(-c(n+1)\) by integrality of the coefficients of \(w_j(y+Y)\). For \(q_j>c\) the corresponding term, up to an error of that same order or higher, is
\[
 (-1)^n \frac{w_j(\beta+\lambda j)}{(x-j)^{n+1}} . \tag{5}
\]
Indeed substitute \(Y=\lambda T\), then replace the numerator truncated through n by its full value at \(T=j-x\). The added terms of degree \(l>n\) have order at least \(-cl+(l-n-1)q_j\ge-c(n+1)\). At the near poles the argument \(\beta+\lambda j\) belongs to \(\mathbb Z_2\), so the numerator in (5) has order at least j.

There are arbitrarily large integers N for which, **simultaneously** for all \(j\le(2N+1)^2\) with \(q_j>c\) and nonzero numerator,
\[
 j\le v(w_j(\beta+\lambda j))\le j+O(\log N). \tag{6}
\]
For rational \(\beta\), clear its fixed denominator and that of \(\lambda\). Every nonzero difference \(\beta+\lambda j-i\) for \(0\le i<j\) has order \(O(\log N)\) by its ordinary size after clearing. For irrational \(\beta\), take a positive integer Q with \(Q\lambda\in\mathbb Z\), so \(Q\beta=Qy-Q\lambda x\in\mathbb Z_2\). Its binary digits change infinitely often. Along arbitrarily large l the residue of \(Q\beta\) modulo \(2^l\) lies in the middle half of the period, since its two leading displayed bits differ. Take \(N=2^{\lfloor l/4\rfloor}\). Then \(|Q\lambda j-Qi|<2^{l-2}\) throughout the stated range, which again bounds every difference order by \(O(\log N)\). Finally, in j consecutive factors the number divisible by a given power of two exceeds the corresponding floor for \(j!\) by at most one. This gives (6).

For \(N\le n\le2N\), terms with \(j>(2N+1)^2\) in (5) have positive order for large N by (2). There is a candidate of order strictly below \(-(n+1)\log_2(N)/2\). Use \(j=x\bmod 2^{\lfloor3\log_2(N)/4\rfloor}\). This tends to infinity because x is not a nonnegative integer, is at most \(N^{3/4}\), and gives \(q_j\ge\lfloor3\log_2(N)/4\rfloor\). Apply (6).

A minimizing term therefore has \(q_j>\log_2(N)/2\). At any such fixed q, two different candidate indices are at least \(2^q>\sqrt N\) apart. By (6) their numerator orders are distinct. Retain only the cheapest at each q. There are \(O(\log N)\) possible q by (2). Each pair of distinct slopes can tie for at most one n. Some integer in \([N,2N]\) has a unique cheapest term, strictly below all truncation errors. Its coefficient cannot vanish. This contradiction proves the claim about formal lines.

## 6. Use the high input bits twice

Return to the hypothesized \(\eta 2^m\) regular addresses. Fix t so large that \(2B_C/2^t<\eta/2\). Group addresses by their low \(m-t\) bits. Groups with at most \(2B_C\) distinct addresses account for fewer than \(\eta 2^m/2\) of them. The union of the remaining low-bit classes thus has fair-bit measure at least \(\eta/2\) for infinitely many m. Their limsup also has measure at least \(\eta/2\), by continuity of probability on the decreasing unions of tails.

Choose an x in this limsup outside the countable exceptions of section 4. It belongs to \(E_C\) because it is approached by regular natural addresses tending to infinity. Every fixed denominator eventually passes its test. For each selected m choose \(2B_C+1\) distinct addresses in the group of x, with one partner k per address. By compactness pass to a subsequence on which their k coordinates converge simultaneously in \(\mathbb Z_2\). Each limit y satisfies \(H(x,y)=0\) by (3) and the threshold in (1). There are at most \(2B_C\) possible limits. Fix two of the selected sequences with the same limit y.

Write \(h=m-t,\ X=a-x,\ Y=k-y\) for either sequence. Then \(v(X)\ge h\) and \(v(Y)\to\infty\). From (3), (4) and the threshold growing faster than m,
\[
 v(Y-\lambda X)\ge 2h-O(1). \tag{7}
\]
In detail, first \(v(Y)\ge h-O(1)\). Otherwise on a subsequence \(Y^r U(0,0)\) would dominate the degree-r Taylor polynomial and its higher-order remainder. Now take the Taylor polynomial through degree \(2r-1\), and use (4) with the same truncation. Evaluating the finite product of truncated factors changes the value by order at least \(2rh-O(1)\). The unit stays of fixed order. Taking the r-th power out and discarding the terms of g of degree at least two proves (7).

For the two different addresses, \(a-a'=2^h b\) with a nonzero ordinary integer \(|b|<2^t\). Subtract (7). The integer \(k-k'\) is divisible by \(2^{h-c}\) for some fixed c, and its quotient has ordinary absolute value below \(2^{t+c}\). Thus the ratios \((k-k')/(a-a')\) range over a **finite** set of rationals and converge to \(\lambda\) in the binary metric. Hence \(\lambda\) is rational.

Sections 4 and 5 now apply. We have \(g(T)=\lambda T\) and rational \(\beta=y-\lambda x\) with the stated slope restrictions. Equation (7) makes \(k-\lambda a-\beta\) divisible, after clearing fixed denominators, by a power with exponent \(2m-O(1)\). Its ordinary size is \(O(2^m)\). It must be exactly zero for all sufficiently large m. This contradicts \(k\ge a\to\infty\) when \(0\le\lambda<1\) or \(\lambda=1,\ \beta<0\). This proves (1).

## Consequence and limits

Subject to this written argument, the large-address contribution to the ordinary upper density is bounded by the same \(2^{-90}\) used in the fair-bit calculation. Thus
\[
 0.06189031222747492318< p_* \le \liminf_{X\to\infty}p(X)
 \le \limsup_{X\to\infty}p(X) <0.06189031222747492444 .
\]

## Unresolved

This does not by itself prove that the ordinary limit exists or equals \(p_*\). The [next argument](CRITICAL-BRANCHES.md) treats the weight of indefinitely continuing high-index branches separately. The Taylor estimates, accumulation argument and affine exclusion here are written proofs for scrutiny, outside the Lean exports.
