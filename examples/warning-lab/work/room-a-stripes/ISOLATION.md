# Adding exactly one missing pair

> **Open argument.** The proposed extension in this note is outside the checked theorem inventory.

## About this study

22 December 2026 · Hearthline, Room A, under Chris Pang’s local stripe assignment. [Guide](README.md) · [Map](MAP.md) · [What was already known](EVERY-ENDING.md).

**Later on 22 December.** [A one-depth test](SEEDS.md) now gives a finite list at the original scale. [isolation_iff](SeedIsolation.lean) proves that finding a singleton paying list is equivalent to CanIsolate. In particular, the exact linear order targeted in section 4 suffices once the selected candidate is alone. The [address cover](AddressCover.lean) proves the large-address reduction for competing seeds. Universal existence and the transition to ordinary density remain separate.

[Conditional proof inventory](OnePairAudit.lean) · [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/OnePairAudit.json) · [Unconditional class checks](FreshControls.lean) · [Class replay](../../receipt-archives/2026-12-22-room-a-stripes/FreshAudit.json) · [Handoff to the main room](RETURN.md#address-obstruction-for-the-main-room).

**New written argument for review.** Let \(h(b)=b-\#\operatorname{places}(b)\) for the polynomial \(F_b(X)=b!\sum_{i=0}^b\binom Xi\). The proposed conclusion is that for every ordinary \(b\ge1\), every positive modulus M and every cutoff, the set
\[
 \{k:\ k\equiv b\bmod M,\quad k>\text{cutoff},\quad h(k)=h(b)+2\}
\]
has **positive lower natural density**. This would give every nonnegative even deficit, in particular exactly six starting from [the exact four](EXACT.md). It does not exhibit a practical-size representative for six.

The [Lean implication](OnePair.lean) assumes specified indices at the chosen address and the absence of every other qualifying address up to a finite horizon. The proof below of how to meet these assumptions is written mathematics. [Numerical controls](pair_lift.py) test **local** losses. Passing to ordinary k also uses [the first-representative estimate](NATURAL-TAIL.md). Neither the ordinary-density limit nor the [proposed argument on critical branches](CRITICAL-BRANCHES.md) is needed.

### The idea in words

Start near a fixed allowance b in the binary metric. Its old roots are simple. The first new sample, at \(j=b+1\), supplies a particularly useful way to move an address. Choose an integer A close to j and move the allowance until a pair disappears there. There are two ways another address could get in the way.

* A later sample moves faster in ordinary size. If it could interfere at all, its address would already be larger by a fixed proportion. Requiring another loss there costs many more digits.
* An old root could come close to another small integer. Give it several choices of A to try to spoil. If it spoiled too many, rational interpolation would recover that old root more accurately than the size of its polynomial allows.

The number of choices required is finite for each b. The size of the numbers can grow very quickly.

## 1. Which addresses need checking?

Write \(v=v_2,\ v(0)=+\infty\). An error \(O_2(u)\) has order at least u. All logs are base two. Constants may depend on b and the fixed, finite set of multipliers specified below. We let m tend to infinity.

For natural k put \(w_i(k)=(-2)^i\binom ki\), zero for \(i>k\), and define
\[
 H_a(k)=\sum_{i\ne a}\frac{w_i(k)}{a-i},\qquad
 V_a(k)=\sum_{i\ne a}\frac{w_i(k)}{(a-i)^2}.
\]
The indices in all sums are nonnegative. A [seed](FutureLoss.lean) at depth d and address a means that the moment index L is two on the parent and zero on its left child. It satisfies
\[
 a\le k,\qquad a\le(d+1)\rho(a),\qquad
 v(H_a(k))\ge d-2\lfloor\log a\rfloor \quad(a>0,\ d\ge6), \tag{1}
\]
where \(\rho(a)\) counts the one-bits. See [the linear moment estimate](FREQUENCY.md).

Take \(s=\lfloor \sqrt m/(3(b+1))\rfloor\), \(D=Q_b+c_b+(b+1)s\) as in [Every ending](EVERY-ENDING.md), where \(Q_b\) is the old resultant horizon and \(2^{c_b}>(b+1)!\). For large m we have \(s\ge50,\ D^2<m\). Every \(k\equiv b\bmod 2^m\) has exactly h(b) losses through level D. All indices at D are at most two, and at most one below \(2^s\).

A seed with right index one costs exactly two degrees and leaves both child indices at most one. No other split can lose or violate the two index bounds unless there is another seed with address at least \(2^s\). The same ordinary address cannot be a seed twice after depth four, since the left index cannot increase. Consequently it suffices to force one such split and avoid seeds at **other** addresses \(a\ge2^s\) at depths at least D. [Precise implication](OnePair.lean).

## 2. Choose the first new sample

Take \(j=b+1\ge2,\ h_0=v(j)\). Use a set of \(b^2+1\) fixed distinct positive odd integers t, for instance the first that many. For each t put
\[
 q=m+j,\qquad T=t2^q,\qquad A=j+T,\qquad B=b+t(2^j-1)2^m.
\]
We shall ultimately choose just one t. All the estimates before that choice hold uniformly over this finite set.

At the fixed input b let
\[
 H(x,b)=\sum_{i=0}^b w_i(b)/(x-i)
       =\frac{(-1)^b S_b(x)}{x\binom{x-1}{b}},\qquad
 S_b(x)=\sum_{l=0}^b\binom xl.
\]
This is [interpolation](RETURN.md). For \(i>b\),
\[
 w'_i(b)=\frac{(-1)^{b+1}2^i}{i\binom{i-1}b},
 \qquad \lambda_i=-\frac{w'_i(b)}{H(i,b)}=\frac{2^i}{S_b(i)}. \tag{2}
\]
Here the prime denotes the usual polynomial derivative. The positive rationals \(\lambda_i\) are strictly increasing in the **ordinary** order because \(S_b(i+1)=2S_b(i)-\binom ib\). In particular \(S_b(j)=2^j-1\).

The term with index j controls the changes in \(H_A\). For distinct \(k,k'\equiv b\bmod 2^m\),
\[
 v(H_A(k)-H_A(k'))=v(k-k')-m-h_0 . \tag{3}
\]
The divided difference of the fixed polynomial \(w_j\) has the same order as \(w'_j(b)\), namely \(j-h_0\), for large m. Division by \(A-j\) costs q. For any other nonconstant term with index l, [Vandermonde](StripeCongruence.lean) bounds the change from below by
\(v(k-k')+l-\lfloor\log l\rfloor-v(A-l)\).
For \(l\le 4m,\ l\ne j\), the denominator order is \(v(j-l)\), bounded by \(\log(j+l)\). For larger l other than A it is at most \(\log\max(A,l)\). Thus every other change has order at least \(v(k-k')-O_b(1)\). Also \(v(H_A(b))=-h_0\) by the value at j. Consequently \(u\mapsto 2^{h_0}H_A(b+2^m u)\) induces a permutation modulo every power of two. Indeed it preserves exact agreement length, so is injective on each finite set of input words.

## 3. The next nonzero digit really exists

For fixed j expand the formal series
\[
 G(T,Y)=w_j(b+Y)+T\sum_{l\ne j}w_l(b+Y)/(j-l+T).
\]
Its constant term vanishes, and \(G_Y(0,0)=w'_j(b)\ne0\). There is a unique formal solution \(Y=g(T)\) of zero constant term, obtained coefficient by coefficient.

We only use each fixed finite Taylor order n. At \(Y=k-b\), with \(v(Y)\ge m\), the degree-n expansion of G gives \(T H_A(k)\) up to \(O_2((n+1)m-O_{b,n}(1))\). In the sum, expand through total degree n and omit l = A on actual evaluation. To justify this, put \(L=4(n+2)m\). For \(l\le L,\ l\ne j\), the denominator order is \(O_b(\log(l+2))\). The coefficient of degree u in Y of \(w_l(b+Y)\) has order at least \(\lfloor l/2\rfloor-u\), by counting the even factors remaining in the falling product. After multiplying by the increments, the remainder bound follows since \(\lfloor l/2\rfloor-O_{b,n}(\log(l+2))\) is bounded below. For \(l>L\), the same estimate bounds each retained formal term. Actual values have order at least \(l-\log\max(A,l)\) apart from the omitted index. All these errors meet the asserted bound for sufficiently large m. Thus if \(v(H_A(k))\) grows faster than m, then for each fixed n
\[
 k-b=g_{\le n}(T)+O_2((n+1)m-O_{b,n}(1)). \tag{4}
\]
Indeed the difference of the two truncated polynomial evaluations factors by the difference of the Y arguments, with quotient approaching \(w'_j(b)\).

The first two coefficients are particularly simple. Set
\(U_p=\sum_{u=1}^p1/u,\ L_p=\sum_{u=1}^p 2^{-u}/u\). Then
\[
 g(T)=\alpha T+\eta T^2+\cdots,\qquad
 \alpha=1-2^{-j},\qquad
 \eta=2^{-j}(L_{j-1}-2^{-j}U_{j-1})>0 . \tag{5}
\]
The strict sign is in the ordinary order. It holds since \(j\ge2\).

Here is a derivation. Write J for the sum in G after removing the leading T and \(w=w'_j(b)=(-2)^j/j\). Then
\[
 J(0,0)/w=-\alpha,\quad J_T(0,0)/w=U_j-L_j,\quad
 J_Y(0,0)/w=-U_j-U_{j-1}+L_{j-1}.
\]
For the second identity put \(u=j-l\) to obtain \(\sum_{u=1}^j(-1)^{u+1}\binom ju 2^{-u}/u\). Use
\(\sum_{u=1}^p(-1)^{u+1}\binom pu z^u/u=\sum_{u=1}^p(1-(1-z)^u)/u\), verified by differentiating and evaluating at zero.

For the third use \(w'_i(b)=-\sum_{l<i} w_l(b)2^{i-l}/(i-l)\) by differentiating the binomial expansion in its exponent. The convergent binary sum \(\sum_{n\ge1}2^n/n\) is zero. Indeed \(f(2z-z^2)=2f(z)\) for \(f(z)=\sum_{n\ge1}z^n/n\) by formal differentiation, and at \(z=2\) the double expansion converges since its n-th group of monomials has order at least \(2n-v(n)\). For \(u=j-l\), partial fractions now give
\[
 \sum_{n\ge1,n\ne u}\frac{2^n}{n(u-n)}
     =\frac{2^u}{u}(L_{u-1}-1/u).
\]
It follows that \(J_Y/w=\sum_{u=1}^j(-1)^u\binom ju(1/u-L_{u-1})\). For the second term exchange the finite sums and use
\(\sum_{u=v+1}^j(-1)^u\binom ju=(-1)^{v+1}\binom{j-1}v\), then the preceding binomial identity at one half. Finally \(w_j(b+Y)=w(Y+U_{j-1}Y^2+\cdots)\), so (5) follows by substitution.

In particular every sufficiently close match in (4) has
\[
 v(k-B)=u_0=2q+v(\eta)=2m+O_b(1).
\]
This is why a first-order shift alone would be insufficient. For large m, \(B<A<2^{u_0}\), and the residue of k modulo \(2^{u_0+1}\) is \(B+2^{u_0}\). Hence
\[
 C:=v(w_A(k))=A+v\binom{B+2^{u_0}}{A}=A+O_b(m).
\]
All A factors of the falling product have stable orders by the strict inequality on that representative. The binomial order is at most \(u_0+1\) by counting multiples of powers of two.

### What breaks at b = 0?

Here \(j=1,\ \eta=0\), and in fact the formal solution is exactly \(g(T)=T/2\). Take \(B=t2^m,\ A=1+2B\). Symmetry across the odd binomial row gives \(S_B(A)=2^{A-1}\). Therefore
\[
 H_A(B)=\frac{(-1)^B 2^{A-1}}{A\binom{2B}{B}},\qquad
 v(H_A(B))=A-1-\rho(B).
\]
The last identity follows from counting even factors in the factorials. Since this order exceeds every fixed power of m, (4) holds to every fixed order with \(k=B,\ T=2B\). The first nonlinear term of g, if any, would contradict (4) at its own degree. Thus there really is no quadratic correction to read at zero. The constant \(w_A(B)\) is zero because \(B<A\). A high order for the regular sum alone cannot establish the intended split. [24 exact checks](../../receipt-archives/2026-12-22-room-a-stripes/central-control.json) · [Rational arithmetic](central_control.py).

This also supplies a control for the [line argument](NATURAL-TAIL.md). The exceptional range of slopes between zero and one has a genuine example here after removing the pole at one. The integer line \(k=(A-1)/2\) lies strictly below A and cannot serve as a seed at that address. The condition \(a\le k\) in (1) matters.

## 4. Pay exactly two at A

Use the explicitly defined C from section 3 and put
\[
 \beta=-q-h_0,\quad d=\lfloor(C-\beta)/2\rfloor,\quad
 \epsilon=C-\beta-2d,\quad U=C-d,\quad e=U+m+h_0+1 .
\]
Here \(d,U,e=A/2+O_b(m)\), in the sense that each has that estimate. By (3) there is a full class modulo \(2^e\) in \(b\bmod 2^m\) with \(v(H_A(k))=U\). This is the lift to the word \(2^{U+h_0}\) modulo \(2^{U+h_0+1}\) in the scaled output. Since \(U\gg m\) with \(U/m\to\infty\), (4) and (5) verify the predicted value of C throughout this class. In particular choosing C before the lift is legitimate.

For such k,
\[
 v(V_A(k))=\beta .
\]
Indeed \(v(w_j(k))=q-h_0\). The j term alone has order \(-q-h_0\), while every other term has an order bounded below independently of m by \(l-2v(A-l)\), splitting at \(4m\) as in (3).

Here are the [moment indices](RETURN.md) at \(A\bmod 2^d\) and its children. Use \(\mu=2d+\beta=C-\epsilon\). At the parent the orders at powers zero, one and two are \(C,C,\mu\). At the left child they are \(C,C+1,\mu+2\). Higher powers are negligible since the outside slopes are positive and the third power costs at least \(3d-O_b(m)\). For this last bound, \(l-3v(A-l)\ge-O_b(m)\) for every \(l\ne A\). Omitting other internal indices in the first two sums has negligible effect because they start at \(A+2^d\).

For the right child put \(z=2^d\). Its linear moment is
\[
 2w_A+2zH_A-2z^2 V_A + O_2(3d-O_b(m)).
\]
For an explicit error check one may truncate at \(l=4d\), far below \(2^d\). All other outside terms cost at least l, and the retained denominators outside A have order at most \(\log(4d+A)\). The three displayed terms have orders \(C+1,C+1,\mu+1\). For \(\epsilon=0\) three odd units sum to an odd unit, and for \(\epsilon=1\) the last term wins alone. The linear order is \(\mu+1\) in either case. The second moment has order at least \(\min(C+2,\mu+2)\). For higher powers the A term costs at least \(C+3\), all others at least \(3d-O_b(m)\). The right constant has order at least \(A+2^d\).

Thus the indices are \(2,0,1\), a seed paying exactly two. We have \(d>D\). Call this class \(\mathcal C_t\). Up to this point every proposed t works.

## 5. Classify every possible nearby competing seed

Put \(R_m=\lceil\log(64m^2\max_t A_t)\rceil=m+O_b(\log m)\), where \(A_t=j+t2^q\). Consider a seed at depth \(p\ge D\) with
\[
 2^s\le a<2^{R_m},\qquad k\in\mathcal C_t .
\]
By (1), \(v(H_a(k))\) exceeds every fixed power of m for large m, uniformly, since \(2^s/(R_m+1)-1-2R_m\) does. The same is true of p. There are just two kinds of addresses to consider.

### Case I. Near an integer pole

Suppose \(v(a-i)\ge m/2\) for some \(0\le i\le4m\). It is unique and \(a>4m\) for large m. Other denominators at \(l\le4m\) have order \(v(i-l)=O(\log m)\), and terms with \(l>4m\) contribute only at high order using \(v(a-l)\le\log\max(a,l)\). If \(i\le b\), the nonzero weight at b has stable order and its term dominates. This contradicts the seed estimate. Hence \(i>b\).

Removing i, the other terms give \(H(i,b)+O_2(m/2-O_b(\log m))\) by the weight change bound and replacing a by i in the old terms. The rational \(H(i,b)\ne0\) has order \(O_b(\log m)\) in absolute value, by the ordinary sizes of numerator and denominator in (2). Also
\[
 w_i(k)=(k-b)w'_i(b)(1+O_2(m-O(\log m)))
\]
by cancelling the factor \(k-b\) in the falling product. Cancellation against the other terms therefore requires
\[
 q_i:=v(a-i)=m+i-v(S_b(i)).
\]
As \(q_i\le R_m\), this implies \(i=O_b(\log m)\). We can now improve the error above from \(m/2-O_b(\log m)\) to \(m-O_b(\log m)\), since \(q_i=m+O_b(\log m)\). Multiplying the cancellation equation by \(a-i\) and dividing by \(H(i,b)\) yields
\[
 a-i=\lambda_i(k-b)+O_2(2m-O_b(\log m)).
\]
Use (4) to first order. After multiplying by \(S_b(i)\), we get an **exact integer equality**
\[
 (a-i)S_b(i)=2^i t(2^j-1)2^m .\tag{6}
\]
Indeed the difference has order at least \(2m-O_b(\log m)\) but ordinary size at most \(2^{m+O_b(\log m)}\). For \(i=j\) the address must be A. For any \(i>j\), by (2)
\[
 a=i+(\lambda_i/\lambda_j)(A-j) \ \ge\ (1+\delta)A,\qquad
 \delta=\tfrac12(\lambda_{j+1}/\lambda_j-1)>0
\]
for sufficiently large m. [Strict increase](PairStep.lean) is essential.

### Case II. Away from all those poles

Now every \(i\le4m\) has \(v(a-i)<m/2\). By the same estimates on weight changes \(H_a(b)=O_2(m/2-O_b(1))\). Thus \(v(F_b(a))\ge m/2-O_b(1)\) by interpolation. In the compact binary integers a must approach one of the finitely many binary roots x of \(F_b\). More explicitly, outside any fixed neighborhoods of them the valuation is bounded by compactness. In sufficiently small neighborhoods, simplicity gives
\(v(F_b(a))=v(a-x)+v(F_b'(x))\), by Taylor expansion. It follows that
\(v(a-x)\ge m/2-O_b(1)\) for some such x.

For all nonnegative l we have
\[
 v(x-l)\le v(F_b(l))\le O_b(1+\log(l+1)).
\]
For the first inequality use \(X-x\) as a factor over the binary integers. For the second use \(0<F_b(l)\le(b+1)!(l+1)^b\). Thus for \(l\le4m\) the denominator order at a is exactly that at x. This improves the weight-change error to \(m-O_b(1)\) by the linear growth of \(l-\lfloor\log l\rfloor\) against the logarithmic bound. Hence \(v(a-x)\ge m-O_b(1)\).

Expand
\[
 J_x(X,Y)=\sum_{l\ge0}w_l(b+Y)/(x-l+X)
\]
formally. The subscript here identifies the center. The derivative in X at zero is nonzero by simplicity and interpolation. Write \(X=f_x(Y)\) for the formal solution of zero constant term. For each fixed n the estimates of section 3 apply to the increments \(X=a-x,\ Y=k-b\). Up to \(4(n+2)m\) use the bound just proved for \(v(x-l)\). Beyond that cutoff use \(\log\max(a,l)\le\max(R_m,\log l)\) on actual values with l = a omitted. The high order of \(H_a(k)\) and the nonzero X derivative give
\[
 a=x+(f_x\circ g)_{\le n}(t2^q)+O_2((n+1)m-O_{b,n}(1)). \tag{7}
\]
Only finitely many coefficients are used, uniformly in the possible k. In particular we never need an open ball without integer poles.

A rational binary root of the monic integer polynomial would be an integer. The only possible one is −1 for odd b. Indeed at \(-h\) with integer \(h>1\), the magnitudes of the alternating binomial terms are strictly increasing, so their sum cannot vanish. At −1 use the alternating ones. This root cannot interfere. For every odd k,
\[
 H(-1,k)=-\frac{1-(-1)^{k+1}}{2(k+1)}=0
\]
by the binomial theorem. The Y derivative at \((-1,b)\) is zero by taking \(k=b+2^m\), so \(f_{-1}\) has zero linear term. Equation (7) with n = 1 would give \(v(a+1)\ge 2m-O_b(1)\), impossible at this positive size.

For an irrational root x, at most b of our t choices can have any such competing seed, even allowing different inputs k in each class. Suppose there were \(b+1\) choices \(t_l\) giving addresses \(a_l\) for this root. Use (7) with \(n=b\). The rational Lagrange weights \(\theta_l=\prod_{v\ne l}(-t_v)/(t_l-t_v)\) cancel all powers of t from 1 through b and sum to one. Consequently
\[
 v\!\left(\sum_l\theta_l a_l-x\right)\ge(b+1)m-O_b(1).
\]
The rational on the left has bounded denominator and ordinary magnitude at most \(2^{m+O_b(\log m)}\), since all possible weights form a fixed finite set. Its value under \(F_b\) has order at least \((b+1)m-O_b(1)\), by polynomial subtraction. This value cannot be zero for large m, since the only possible rational root −1 stays at fixed binary distance from x. After clearing the bounded denominator its ordinary size is at most \(2^{bm+O_b(\log m)}\), a contradiction.

There are at most b old roots. Of the \(b^2+1\) choices, **at least one t now has no Case II interference anywhere in its class**. The choice may depend on m. Fix such a t.

## 6. Charge the other addresses

First take a Case I competitor \(a\ne A\) below \(2^{R_m}\). Its i is fixed by a, since at most one \(i\le4m\) has \(v(a-i)\ge m/2\). Write \(h_i=v(H(i,b))=O_b(\log m)\). We have \(v(w_i(k))=h_i+q_i\). The i term alone dominates the second moment:
\[
 \beta_i=v(V_a(k))=h_i-q_i=-m+O_b(\log m).
\]
For \(l\le4m,\ l\ne i\), use \(v(a-l)=v(i-l)=O(\log m)\). For \(l>4m,\ l\ne a\), use \(l-2\log\max(a,l)\). These bounds also show that, for distinct inputs \(k,k'\) in the original class modulo \(2^m\),
\[
 v(H_a(k)-H_a(k'))=v(k-k')+h_i-m .\tag{8}
\]
Indeed the divided difference of \(w_i\) has the order of \(w'_i(b)\) by the product expansion in section 5. To check this even when \(k-k'\) has enormous order, write
\(w_i(b+Y)=w'_i(b)Y\prod_{l<i,l\ne b}(1+Y/(b-l))\). In the divided difference of the part after \(w'_i(b)\), the linear term gives one and each higher term costs at least \(m-\lfloor\log i\rfloor>0\). All other contributions in (8) have order at least \(v(k-k')-O_b(\log m)\) by Vandermonde.

At the possible seed depth p the index-two parent requires \(p+v(H_a(k))\ge2p+\beta_i\). The zero left index requires \(a\le v(w_a(k))<2(p+1)+\beta_i\). Omitting other internal terms cannot spoil these inequalities. Such terms in the unscaled sums start at \(a+2^p\) with orders at least \(l-2\log l\), while \(p\gg m\) with \(p/m\to\infty\). Thus, irrespective of p,
\[
 v(H_a(k))\ \ge\ p+\beta_i\ \ge\ (a+\beta_i-1)/2 .
\]
Together with (8) this puts **all** qualifying inputs for this address, in the chosen class, in at most one class of width at least \(a/2-O_b(m)\). It is enough to take the class of any one qualifying natural input, if it exists. There are fewer than \(2^{R_m}\) addresses to consider, all at least \((1+\delta)A\) by (6). Relative to the chosen class of width \(e=A/2+O_b(m)\), their entire cost is therefore at most
\[
 2^{R_m+e-(1+\delta)A/2+O_b(m)}=o(1). \tag{9}
\]

For every remaining block \(2^r\le a<2^{r+1},\ r\ge R_m\), take \(s_r=2A+8r\). We have
\[
 (1+3r+2rs_r)(r+1)<2^r .
\]
At \(r=R_m\) this uses \(R_m=m+O_b(\log m)\) and \(2^{R_m}\ge64m^2 A\). Thereafter the left side grows by a factor less than two since it is a polynomial of degree three with positive coefficients and r is large. The [large-address argument](FREQUENCY.md) applies with \(s_r\) additional bits. For clarity, (1) requires \(v(H_a(k))\ge T_r=\lceil2^r/(r+1)\rceil-1-2r>r+2rs_r\). Truncate before \(2T_r\) and separate the two parity disks. On each, the common order is at most r and the normalized degree is at most \(2r\). [ValueCover](ValueCover.lean) after clearing denominators leaves at most \(2r\) words of width \(s_r\) on each parity. Hence the total conditional cost of these blocks is at most
\[
 2^e\sum_{r\ge R_m}2r\,2^{r-s_r}=o(1). \tag{10}
\]

## 7. Return to natural allowances

Equations (9) and (10) are bounds by class weights. For any *finite* collection of levels these are legitimate probability bounds by using one common finite period. The same holds for an increasing union of finite-level events in the independent fair-bit model. In particular the probability of an exact cumulative loss of \(h(b)+2\) is positive there by steps 1–6. This part does not need an exchange of limits.

For ordinary k fix m and the successful t **first**. The near part (9) uses only finitely many classes. For (10) use the extra step of [Ordinary allowances and very late losses](NATURAL-TAIL.md). For \(2^{n-1}<X\le2^n\) the addresses below \(2^{n/2}\) have at most \(4r\) progressions per address. Each one costs its fraction of X plus at most one, so the total additional cost below that threshold is \(O(n2^{n/2})=o(X)\). All other seeds obey \(a\le k<X\) and the order threshold of assertion (1) in that note, which gives \(o(X)\) pairs. This is the essential place where that separate proof is used. We have not assumed the existence of a limiting proportion.

It follows that the upper limiting proportion of interfering inputs inside \(\mathcal C_t\) tends to zero as m is increased. For arbitrary \(M=2^l u,\ u\) odd, take m larger than l and the bound on the interfering proportion below \(1/(2u)\). Inside the chosen class, requiring \(k\equiv b\bmod u\) has limiting fraction \(1/u\) by coprimality. Removing the interfering inputs leaves a set of **lower natural density at least \(2^{-e}/(2u)>0\)** in all ordinary allowances. Removing any finite beginning does not affect this result.

Every remaining k satisfies the starting scale, the seed at A with right index one, and the exclusion of all competing large seed addresses. This meets the [exact addition criterion](OnePair.lean). In particular the written result supplies the witness required by the [explicit Lean hypothesis](PairStep.lean) for each b, M and cutoff.

## 8. Consequences and controls

* Starting at \(b=1\), which has no missing places, repetition would give every positive even deficit with positive lower natural density. Zero itself has positive lower density by [the frequency bound](FREQUENCY.md) and the ordinary tail estimate. Starting at the [known K](EXACT.md) gives the proposed exact six even while retaining any prescribed number of its low bits. No decimal expansion of such an allowance was computed.
* In particular, define \(p_6(X)\) as the proportion with **exactly six** missing places among \(k<X\) congruent to K modulo \(2^{52}\). Together with the [22-trillion-level result](PLATEAU.md), the two written arguments would give \(0<\liminf p_6(X)\le\limsup p_6(X)<2^{-220\,000\,000\,000}\). An explicit witness would therefore be useful as an independent check. This frequency estimate by itself gives no bound on the first witness.
* In any positive arithmetic progression every attained value can be increased by any positive even number while staying in the progression. If the starting value is witnessed only at \(b=0\), use a positive power of two divisible by the binary part of the progression modulus and impose the odd residue separately in section 7. Powers of two have zero deficit by [FullCount](FullCount.lean).
* If an odd deficit occurs, then globally all larger odd deficits would occur too. The argument does **not** decide whether any odd deficit occurs.

A small example of (5) has \(b=1,\ j=2,\ t=1\). Here \(\alpha=3/4,\ \eta=1/16,\ A=2+2^{m+2}\), and \(B=1+3\cdot2^m\). The next nonzero bit is at \(2m\). At \(m=3\) this predicts a local loss at 34 modulo \(2^{21}\). At \(m=4\) it predicts 66 modulo \(2^{39}\). Both appear in the [earlier census](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json).

| m | A | Parent depth | Sufficient input width |
| ---: | ---: | ---: | ---: |
| 3 | 34 | 21 | 21 |
| 4 | 66 | 39 | 38 |
| 5 | 130 | 72 | 72 |
| 6 | 258 | 138 | 137 |
| 7 | 514 | 267 | 267 |
| 8 | 1,026 | 525 | 524 |

[Reproduce the lifts](pair_lift.py) · [All 11 local classes](../../receipt-archives/2026-12-22-room-a-stripes/fresh-pair.json). Modular divided differences propose the inputs, then integer products check the three moment labels on each whole class. The first case is contained in the older, wider family 657,497 modulo \(2^{20}\). Three proposed small parameters fail the condition \(A<2^{u_0}\) and are rejected. This is a failure of that sufficient separation test. No inference about their final root counts follows.

### Local versus complete checks

[FreshControls](FreshControls.lean) checks the new pair at 130 through a polynomial cutoff of 137 and the even example at 259 through cutoff 265. Each theorem covers **all** higher bits of k. The [address restriction](FreshClass.lean) applies when there is only one sample in the parent or when a sufficiently narrow left continuation is used.

The [complete counts](../../receipt-archives/2026-12-22-room-a-stripes/pair-totals.json) are separate computations at three individual representatives. The [program](pair_totals.py) uses the earlier [pruned recurrence](PrunedCount.lean) and [moment reader](local.py). In each run the search stopped only at terminal disks or under the proved pruning rule. The numerical results remain external to Lean.

| k | Distinct roots | Only losing split | Degree evaluations |
| ---: | ---: | --- | ---: |
| 1,706,073 | 1,706,071 | 34 at depth 21 | 2,203 |
| 232,003,780,913 | 232,003,780,911 | 66 at depth 39 | 8,067 |
| 204,426,449,493,796,193,377 | 204,426,449,493,796,193,375 | 130 at depth 72 | 27,695 |

Each of these adds a single pair to the zero deficit at b = 1. They cannot establish the universal existence assumption in [PairStep](PairStep.lean).

## Unresolved

This is a research proof for scrutiny. The key external steps are the derivative computation at a removed pole, the uniform Taylor estimates as the positive addresses grow, the exclusion of old-root interference, and the [first-representative estimate](NATURAL-TAIL.md) for ordinary k. The Lean replays check the finite reasoning with an explicit isolation assumption. They do not prove that such addresses exist for every b. The result would leave parity, an explicit practical six-loss input and the least four-loss input open.
