# Why 14 and 27 travel together

## About this study

**Follow-up on 22 December.** [The reflection proof](REFLECTION.md) now covers every address in the run-of-ones family, including the fourth extension. [The lookup](LOCATOR.md) uses one address per allowance. The failure at 138 remains a control outside that family.

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Try the endings](stripes.html) · [How the quarter pattern breaks](QUARTERS.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

**Later on 22 December.** [The run-of-ones family](RUNS.md) now proves the full local loss rule at \(2^n-2^p+2\) for \(3\le p<n\), including \(2^p+2\) when \(n=p+1\). This uses the two parities separately. Its scope overlaps the two-one-bit study here and also includes addresses such as 26 and 58.

The common split is at **root address 10 modulo 128**. Reflecting the allowance k to \(9-k\) exchanges 14 and 27 modulo 32, and also exchanges the exceptions 59 and 78 modulo 128. This is a symmetry of the loss at that split. **One step later it fails.** At address 138 modulo 256, k = 187 loses two, while the reflected allowance \(2^e-50\) loses zero for every \(e\ge10\), even though the two add to \(137\bmod 2^e\).

[MirrorControls](MirrorControls.lean) checks both statements for the original polynomial. The [reflection identity](MirrorLaw.lean) and [its precision](MirrorPrecision.lean) explain how the address enters the arithmetic. [TwoDepths](TwoDepths.lean) also checks that address 132 can lose at depth 72 on one family and at depth 73 on another.

**General rule, written mathematics plus finite checks.** We classify every loss at a normalized address having exactly two one-bits, for all allowances and all depths. This statement uses the [written moment identification](RETURN.md), the argument below, and [522 finite initial checks](../../receipt-archives/2026-12-22-room-a-stripes/mirror.json). [Both proof readers](../../receipt-archives/2026-12-22-room-a-stripes/MirrorAudit.json) check important steps and the examples. There is no single kernel theorem asserting the whole classification.

## 1. Reading the rule

Let
\[
 A=2^q+J,\quad J=2^r,\quad 0\le r<q .
\]
The address is \(A\bmod 2^d,\ d>q\), with A the ordinary least representative. The allowance is k. We ask how many degrees vanish at this **one split**. At most two vanish here.

* **Odd A** (\(r=0\)) never loses at this address. It can send a three to the right. Section 6 explains why.
* **Even A** requires \(q\ge J+r\). Moreover, the first set bit of k at or above position r must be **exactly** at \(q-J\). Bit positions start at zero. Hence a fixed k gives at most **one candidate q for each r**. Since a loss here requires \(A\le k\), one need only consider \(2^r\le\log_2 k\) for positive k.
* For each eligible pair \((q,r)\) and each low word \(b=k\bmod J\), compute a word B and its next bit position u as in section 2. Set
\[
  2d+\epsilon=2^q+u+q,\quad \epsilon\in\{0,1\},
  \qquad N=d+\epsilon-J .
\]
  This is the **only possible depth** for this b. The word B also determines a unique extension of length N at which the parent has index two and its left child has index zero. All other allowances with low word b have zero loss at this address.
* If \(\epsilon=1\), that whole N-bit class loses two. If \(\epsilon=0\), exactly **three of its four** extensions to \(N+2\) bits lose two. The fourth sends an index three to the right. Section 3 gives the two-bit test.
* The map \(k\mapsto A-1-k\), taken modulo the relevant power of two, exchanges the predictions for b and \(J-1-b\), preserving the depth and the loss.

The last claim does not make k and its reflected word interchangeable elsewhere in the tree. The counterexample at 138 rules out that extension even with arbitrarily many digits specified. For a fixed \((q,r)\) the exact contribution to the **mean** number lost is twice the sum over b of \(2^{-N}\) when \(\epsilon=1\) and \(3\cdot2^{-N-2}\) when \(\epsilon=0\). At a given address the classes are disjoint, so the sum itself is its probability of any loss. Different addresses can both charge the same input.

| Address A | Possible losing depths | Fair-bit mass at this address, all depths combined |
| ---: | --- | ---: |
| 10 | 7 | \(3/64\) |
| 18 | 12 | \(3/2048\) |
| 34 | 21 | \(1/2^{19}\) |
| 66 | 39 | \(3/2^{38}\) |
| 68 | 38 | \(3/2^{34}\) |
| 130 | 72 | \(1/2^{70}\) |
| 132 | 72 and 73 | \(9/2^{70}\) |

[Arithmetic and product checks](two_bits.py). The first five addresses account for all 22 two-one-bit loss classes in the earlier table through depth 71. Of the original 127 losing allowances through 2,048, 96 lose at 10 and three more at 18. The remaining 28 lose at addresses with more one-bits.

## 2. The first and next allowance words

Write \(v=v_2\) with \(v(0)=+\infty\), \(w_i(y)=(-2)^i\binom yi\), and
\[
 H(y)=\sum_{i\ge0,\ i\ne A}\frac{w_i(y)}{A-i},\qquad
 V(y)=\sum_{i\ge0,\ i\ne A}\frac{w_i(y)}{(A-i)^2}.
\]
These sums stop at y for natural inputs. Put \(g=q-J,\ \tau=g+r\). For natural \(y,y'\) of the same residue modulo J with \(n=v(y-y')\) finite, we have
\[
 v(H(y)-H(y'))=n-\tau . \tag{1}
\]
Indeed \(v\big(\binom yJ-\binom{y'}J\big)=n-r\). Use the binomial addition formula, with the larger input written as the smaller plus a difference divisible by \(2^n\). The term using J entries from the difference has exact order \(n-r\), since \(\binom{\lvert y-y'\rvert-1}{J-1}\) is odd. Every smaller positive choice costs at least \(n-r+1\). At index J the denominator costs q. For every other positive index i except A,
\(v(A-i)\le\lfloor\log_2 i\rfloor\), since below \(2^q\) it is \(v(J-i)\) and above it the gap is no larger than i. The [weight-change bound](StripeCongruence.lean) gives order at least \(n+i-2\lfloor\log_2 i\rfloor\ge n\) for those changes. This proves (1) when \(q\ge J+r,\ r\ge1\). It also works for \(r=0,q\ge2\). We use \(q=1,r=0\) separately below.

For \(y=b<J\), \(v(H(b))=-r\) by the zero term. Thus the scaled output \(2^r H\) is odd at b. In the class \(b\bmod J\), matching the first digit requires that \(v(y-b)=g\). On the subfamily \(y=b+2^g l\), (1) makes the map \(l\mapsto 2^r H(y)\) an exact isometry. It permutes the words at each finite width. Choose B as the unique \(0\le B<2^q\) with \(B\equiv b\bmod 2^g\) and
\[
 v(H(B))\ge q-\tau .
\]
In particular \(v(B-b)=g\), so \(J\le B<2^q\). Set \(u=v(H(B))+\tau\). This is finite. Interpolation gives
\[
 H(B)=\frac{(-1)^B S_B(A)}{A\binom{A-1}B},\qquad
 u=v(S_B(A))+q-2J .
\]
The denominator has order \(J+r\). In subtracting B from \(A-1=2^q+J-1\) the borrow starts at g, the first set bit of B at or above r. It continues through \(q-1\), costing \(q-g=J\) bits. The additional factor A costs r. The denominator order equals q only in the special case \(g=r\).

For even A the needed strict bound is
\[
 q\le u<T,\qquad T=2^q+q-2J .\tag{2}
\]
This is just \(v(S_B(A))<2^q\) for the upper inequality. For \(q\ge32\) use [room_above](MirrorRoom.lean), valid for every even \(J\le q\), independently of B. For \(q<32\) there are 522 possible \((q,r,b)\) with \(r\ge1,\ J+r\le q\). The [finite program](two_bits.py) lists B and verifies the order independently with a common denominator. It truncates \(2^qH(B)\) before \(3q+5\) terms. Since \(B<A\) every later term has order at least its index. The recorded order must be strictly below that cutoff or the check fails.

### A closed form for widely separated bits

When \(q\ge 2J+r-1\) there is no search for B or u:
\[
  B=b+2^g S_b(J),\qquad u=2g-r+1 .\tag{3}
\]
To verify this, \(S_b(J)\) is odd because J is a power of two and \(b<J\). It lies strictly between zero and \(2^J\), so the proposed B is below \(2^q\). Put \(Z=B-b\), of order g. In \(H(B)\), combine the J term with the old sum \(\sum_{i\le b}w_i(b)/(J-i)\). By interpolation the latter is \((-1)^b S_b(J)/(J\binom{J-1}b)\). The linear approximation \(w'_J(b)Z/2^q\) cancels it exactly, since \(w'_J(b)=(-1)^{b+1}2^J/(J\binom{J-1}b)\). This uses the same derivative as [the isolated-pair argument](ISOLATION.md).

The correction is read from
\[
 \frac{w_J(b+Z)}{w'_J(b)Z}
    =\prod_{0\le i<J,\ i\ne b}\left(1+\frac Z{b-i}\right).
\]
Among the nonzero distances \(|b-i|\) exactly one has order \(r-1\), the distance \(J/2\). All other nonconstant choices cost more than \(g-r+1\), and any product of two costs more as well. So the correction to H has exact order \(g-2r+1\) after accounting for the order \(-r\) of the linear term. All competing weight changes have order at least g by the proof of (1). Replacing the old denominators \(J-i\) by \(A-i\) costs at least \(q-2r>g-2r+1\). Therefore \(v(H(B))=g-2r+1\), giving \(u=2g-r+1\ge q\). This proves (3). In this range d and \(\epsilon\) are independent of b. The depth is \(\lfloor(2^q+3q-2J-r+1)/2\rfloor\), and \(\epsilon=1\) exactly when \(q-r\) is even.

## 3. Why the split is unique and how to test it

Use [the moment formula](RETURN.md). For \(d\ge4\) the right child is positive. With only two one-bits the index is at most two by [the candidate argument](PARITY.md). The no-single rule makes a loss possible only at indices \(2,0,1\) on parent, left and right. Call the parent and left conditions a seed. In particular a seed requires \(A\le k\). The small depths \(d<4\) have no loss by [the shallow check](shallow.py).

For a seed, the constant order C at the parent is at least the minimum. The linear moment must cancel at its cheapest individual order for the minimum to be attained at power two. Indeed every outside term becomes strictly more expensive at the next power. The only competing terms at power one are 0 and J. Their orders must agree, so
\[
 v(w_J(k))=q-r,\qquad q\ge J+r.
\]
In particular \(v(k-b)=g\) by the binomial calculation in (1). The second moment is then controlled by J alone. In unscaled form \(v(V(k))=-q-r\). The zero term has order \(-2r\) and the others have order at least zero.

For clarity, the use of full H and V rather than sums truncated at the next internal index is harmless. The omitted indices begin at \(A+2^d\). After multiplication by \(2^d\) or \(2^{2d}\), the orders there exceed \(2d+2\) by \(v(w_i)\ge i,\ v(A-i)\le\log_2 i\). For the parent this gives the minimum \(\mu=2d-q-r\). At the left child the second moment costs \(\mu+2\). Hence
\[
 C=v(w_A(k))=\mu+\epsilon,\quad \epsilon\in\{0,1\},\qquad
 v(H(k))+\tau\ge d+\epsilon-J .\tag{4}
\]
Indeed the left constant must be strictly cheaper than both positive powers. Conversely these tests and the tie at J suffice for the seed. At higher powers the J term gains \(d-q\) per step and all other terms are more expensive. For powers \(\ell\ge3\), one can first use \(i-3\lfloor\log_2 i\rfloor\ge-2\) for \(i\ne0,J,A\), then positive slopes. The third power costs at least \(\mu+d-q\). At any seed under consideration \(d\ge q+2\), either from \(C\ge A\) and (4) or from the depth bounds below.

Write \(B_0=k\bmod 2^q\) and \(u_0=v(k-B_0)\). Since \(B_0\ge J\) and \(k\ge A\), \(u_0\) is finite and at least q. Subtracting A from k costs \(g-r\) borrows starting at r and \(u_0-q\) starting at q. Thus
\[
 C=2^q+u_0-r,\qquad 2d+\epsilon=2^q+u_0+q .
\]
The right side of the last inequality of (4) is \(\lceil(T+u_0)/2\rceil\), at least q. Hence \(B_0=B\) by the uniqueness of the lift through q. If \(u_0\ne u\), (1) gives \(v(H(k))+\tau=\min(u_0,u)\), impossible by (2) and [forced_order](MirrorRoom.lean). So \(u_0=u\). This fixes d and \(\epsilon\). By [depth_bounds](MirrorRoom.lean), \(N=d+\epsilon-J>u\). The output test in (4) now selects a unique class of k modulo \(2^N\) within the given b by (1). Its first high bit is automatically at u, because the B value has exactly that output order. In particular even its least nonnegative representative is at least \(B+2^u\ge A\).

### The right child

The following polynomial modulo four suffices:
\[
 Q(Y)=2^{-\mu}\big(w_A(k)+2^d H(k)Y-2^{2d} V(k)Y^2\big).
\]
The higher terms vanish at this precision. At the right child the linear moment divided by \(2^{\mu+1}\) equals \(Q(1)\bmod4\), the quadratic moment divided by \(2^{\mu+2}\) equals \(-2^{-\mu}(w_A+2^{2d}V)\bmod2\), and the cubic moment divided by \(2^{\mu+3}\) equals \(2^{-\mu}w_A\bmod2\). These follow by expanding about A and separating its own term, which is now outside. One can truncate first at \(i=4d\) for \(d\ge5\), since later outside contributions cost at least their index and all relevant denominators have order below d apart from A. The right constant is also negligible. The finitely many smaller depths use the shallow check.

If \(\epsilon=1\), \(Q(1)\) is odd and the right index is one. If \(\epsilon=0\), the quadratic expression above is even and the cubic is odd. Thus the right index is **three** just when \(Q(1)\equiv0\bmod4\), and **one** otherwise.

For \(\epsilon=0\), changing k at bit \(n\ge N\) changes the scaled linear coefficient in Q at precisely bit \(n-N\) by (1). Its other two coefficients change later. For the constant, all distances \(k-i,\ 0\le i<A\) have order at most u, because \(k\bmod2^{u+1}=2^u+B\ge A\). After scaling, changing each factor costs at least \(n-u>n-N\) digits. For the quadratic coefficient the J term changes at order \(n+J-q\), higher than \(n-N\) by \(d-q\). Every other change costs still more by the same denominator estimates. Therefore the four lifts modulo \(2^{N+2}\) give all four residues for \(Q(1)\). Exactly one keeps the pair. When computing \(Q(1)\) in the even-address case the term \(2^{2d-\mu} V\) modulo four can be replaced by \(w_J/2^{q-r}\), because \(q-r\ge J\ge2\).

## 4. Why the endings reflect

The derivative identity behind the pairing has no valuation hypotheses. For \(a=n+1\) define the polynomial in the **allowance** Y
\[
 R_a(Y)=\sum_{i=0}^{a-1}\frac{w_i(Y)}{a-i}.
\]
Then
\[
 \boxed{(-1)^a R_a(a-1-Y)=R_a(Y)+w'_a(Y)} .\tag{5}
\]
At an integer \(0\le j<a\), the regular value is \((-1)^jS_j(a)/(a\binom{a-1}j)\) and the derivative is \((-1)^{j+1}2^a/(a\binom{a-1}j)\). Use the complementary cutoffs \(S_j(a)+S_{a-1-j}(a)=2^a\). This gives \(a\) equalities between polynomials of degree at most \(a-1\). [MirrorKernel](MirrorKernel.lean) defines the cleared polynomial with scale \((a-1)!\,a!\). [complement](MirrorLaw.lean) proves (5) at that scale over the integers.

Take \(a=A\) even. For paired classes \(B'=A-1-B\) lies in \([J,2^q)\), has low word \(J-1-b\), and has the same two binomial orders as B. Indeed the binomial denominators agree, the positive numerators sum to \(2^A\), and both are strictly smaller than \(2^A\). Thus \(v(H(B'))=v(H(B))\). By (1), \(B'\) is exactly the unique lifted low word for the reflected class. In particular u, d and \(\epsilon\) agree.

For a candidate k put \(k^*=A-1-k\), possibly negative. Extend the binomial polynomials to negative integers by the falling product. Their values there are integral since \(\binom{-l}i=(-1)^i\binom{l+i-1}i\) for positive l. The change bounds for each fixed polynomial extend to negative integers by approximation by natural numbers with increasingly many matching bits. In (5), \(w_A(k^*)=w_A(k)\) by reflecting all A factors. Removing one factor from that product costs at most u since every factor \(k-i\) has order at most u. Hence
\[
 v(w'_A(k))\ge C-u=2^q-r
\]
by the [derivative bound](MirrorPrecision.lean). The tail after index A in H has order at least \(A+1\). In particular \(H(k^*)\) agrees with \(H(k)\) to order \(2^q-r\), enough to preserve the linear output test and even its two extra digits when \(\epsilon=0\), since \(d-q-r+2\le2^q-r\). If \(\epsilon=1\) only \(d-q-r+1\) is needed. One may equivalently apply (5) just to \(R_A\) and take the tails on the two natural representatives separately.

When \(\epsilon=0\), also \(w_J(k^*)\equiv w_J(k)\) through order \(q+J-r\). Indeed \(k^*=J-1-k+2^q\), reflection of the J factors preserves their product, and the change bound supplies that order. After scaling, the quadratic coefficient is therefore unchanged modulo four. The constant is unchanged exactly. Replacing \(k^*\) by any natural representative modulo \(2^{N+2}\) preserves the three coefficients modulo four by section 3. With \(\epsilon=1\) the width N alone suffices. The necessity of the same tests for the reflected input gives the converse as well, or simply reflect twice.

## 5. Reading the original stripes by hand

At \(A=10,\ J=2,\ q=3\) the two low words b = 0,1 give \(B=6,3\), respectively. For both, \(u=3,\ d=7,\ \epsilon=0,\ N=5\). The selected classes are 14 and 27 modulo 32. The table shows the residues of Q at one.

| k modulo 128 | 14 | 46 | 78 | 110 | 27 | 59 | 91 | 123 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(Q(1)\bmod4\) | 2 | 1 | 0 | 3 | 3 | 0 | 1 | 2 |
| Lost here | 2 | 2 | 0 | 2 | 2 | 0 | 2 | 2 |

This gives [the original six residues](StripeOrigin.lean). The zero entries go to \(10+2^7=138\) with index three. The [next calculation](QUARTERS.md) explains how the two routes subsequently differ.

At 18, the analogous N-bit words are 29 and 1,012 modulo 1,024. The two survivors are 2,077 and 2,036 modulo 4,096. This puts 29, 1,012 and 1,053 outside the old stripes with a loss at 18, and 2,036 through to 4,114. [Original comparison](../../receipt-archives/2026-12-22-room-a-stripes/mirror-control.json).

At 132, words \(b=0,3\) have \(u=11\), while \(b=1,2\) have \(u=9\). That is why a single depth cannot describe the whole address. The two full families
\[
 \begin{array}{c|cc}
 k&\text{loss at depth 72}&\text{loss at depth 73}\\ \hline
 473939444017830175305\bmod 2^{70}&2&0\\
 505980023276903266344\bmod 2^{71}&0&2
 \end{array}
\]
are checked in [both_depths](TwoDepths.lean) on the original polynomial. The final cutoffs 136 and 138 include the next factor needed by the right child.

## 6. Why the odd two-bit addresses never cost a pair

Put \(J=1,\ A=2^q+1,\ q\ge1\). First take depths at least four. The same necessary linear tie forces \(v(k)=q-1\). The argument for (1) still holds when \(q=1\), since at the two potentially tied indices 2 and 4 the gaps from 3 are odd. Here \(B=2^{q-1}\) and the central identity
\[
 S_B(A)=2^{A-1},\qquad v\left(\binom{2B}{B}\right)=1
\]
gives \(u=T=2^q+q-2\). For a seed the comparison with \(\min(u,u_0)\) still forces \(u_0=u\), because for unequal values the smaller is strictly below their ceiling average. Consequently \(d=u+1,\ \epsilon=0,\ k\equiv B+2^{d-1}\bmod2^d\). For \(q=1\) this would require depth two, already excluded by the shallow no-loss checks. For \(q\ge2\) we have \(d\ge5\).

The central input \(z=2k+1\) now belongs to the **right** child \(a=A+2^d\bmod 2^{d+1}\). Its index cannot be one. To see why, put \(h=d+1\). The address a has three one-bits. If the index were one, the first moment at that child would have order \(\mu\le3h\). In the sum
\[
 \sum_{i\le k}\frac{w_i(k)}{z-i},
\]
the terms outside the child then have total order exactly \(\mu-h\le2h\). Expand the outside denominators around a and substitute \((z-a)/2^h\). The first moment is the last minimum, so all higher powers are strictly more expensive.

Each internal i is at least \(2^d\) and costs at least \(i-\lfloor\log_2 i\rfloor-1\), even if \(z-i\) is highly divisible. For odd \(i=2l+1\), the factor \(k-l\) of the falling product has order \(v(z-i)-1\). Counting multiples in i consecutive integers gives at least \(v(z-i)-1-\lfloor\log_2 i\rfloor\) extra powers beyond \(v(i!)\). For even i the denominator is odd. Thus each internal term costs more than \(2h\).

But the entire sum has order \(2k-\rho(k)\), by the same central identity at z. This exceeds \(2h\) since \(k\ge2^{d-1}\) and this order increases with k. This contradiction precludes right index one. The only possible loss at a seed would require that index, so the split preserves both places. At the indicated class a seed really occurs, since (1) makes the linear terms cancel at least to the required order. It sends an index three to the right by the balance and no-single rules.

## 7. A restriction on the next odd-loss search

A candidate for the first parity failure in [Flow](FLOW.md) must have index three, with a left child of index zero. Suppose its ordinary address has exactly three one-bits, \(a=2^p+A\) with \(p>q\). For \(p\ge4\), the index at the birth of the top bit, depth \(p+1\), must already be three. Later left moves cannot raise it. But its parent A has index at most two. So that parent must have been a seed with **no** loss at depth p. This leaves precisely the fourth lifts when \(\epsilon=0\), or the central survivor of section 6 for odd A. In particular, for even A with \(q\ge 2J+r-1\), the top bit position p is forced to the one number in (3) and \(q-r\) must be odd. Three one-bits alone are nowhere near sufficient.

## Evidence and limits

The [first program](two_bits.py) uses modular falling products to propose B and a least common denominator with direct binomial coefficients to verify its order. For \(q<32\) it checks every initial branch allowed by \(J+r\le q\). The [control](mirror_control.py) independently counts the borrows and directly sums 36 ordinary binomial rows. Starting the borrow at r instead of g would give a wrong denominator order in 492 of the 522 cases. The program also compares all 2,047 original inputs.

For \(q\le9,\ r\ge1\) the first program lifts through N and tests every predicted case by the earlier integer-product reader. It also checks six odd addresses and reruns the shallow tests. The [receipt](../../receipt-archives/2026-12-22-room-a-stripes/mirror.json) has 102 even-address cells, 386 one-sample checks and 88 two-sample checks. The finite comparison through depth 71 did not need any larger q, since a seed has \(2d+1\ge A+q+r\) and new q of ten or more make A exceed 1,024.

## Unresolved

The two-bit rule does not exclude critical collisions at addresses with more set bits. The full derivation from the moment formula, including the small initial table, is outside Lean. The polynomial symmetry alone does not preserve a loss once the quadratic coefficient is no longer stable to the two required bits.
