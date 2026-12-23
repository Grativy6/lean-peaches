# When can a binary split lose an odd number?

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Starting point](RETURN.md) · [Source map](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

**Later extension.** [The first-transition argument](FLOW.md) uses the same finite checks to improve the all-allowance depth guarantee below to every \(d<1\,574\,122\,160\,956\,548\,404\,565\). It also bounds the frequency of any potential exception.

**Result with mixed evidence.** Write \(D(a,d)\) for the normalized degree on the disk \(X\equiv a\bmod 2^d\), using \(0\le a<2^d\). For the cleared binomial polynomials \(F_k=k!\sum_{i=0}^k\binom Xi\), the argument and finite class checks below give

\[
 D(a,d)-D(a,d+1)-D(a+2^d,d+1)\in\{0,2\}
 \quad\text{if}\quad k<2^{72}\ \text{or}\ d\le2^{64}.
\]

The first range includes every depth. The second includes every allowance. Neither range limits the number of different splits that can lose pairs.

For \(k<2^{72}\), **the number of missing distinct binary roots is even** by the mixed argument below. Originally the conclusion required a separate simplicity assumption. The later [complex argument](SIMPLE.md) proves that no multiple root is possible for any k. The remaining external steps are the local formula and the class computation.

**Where the evidence changes.** Lean checks the general moment bound, two-sample arithmetic, compactness and the implications from explicit [Evidence hypotheses](ParityLogic.lean). The application of the moment formula to this polynomial, the coverage argument below and the finite table are supported by written mathematics and executable checks. The recorded Lean conclusion [takes hypotheses](EvenConditional.lean). No Lean theorem in this chapter asserts that the entire Python table satisfies them.

**A shorter formal interface.** [DegreeParity](DegreeParity.lean) now defines the index directly as normalized degree plus one minus the sample count. It proves the balance and address bounds from the polynomial, using [a scaled shift](DENSITY.md). The later [Stripes.Density.even_of_checks](LocalParity.lean) requires only three finite conditions, covering shallow splits, transitions from index three, and the terminating frontier. The external computation still needs the argument identifying its measured indices with this degree definition.

## 1. The index that can grow by at most one

Let \(I\) be the number of interpolation indices \(0,\ldots,k\) in a disk. The [local degree formula](RETURN.md) gives
\[
 D=I-1+L,\qquad \delta=1+L-L_0-L_1,
\]
where \(\delta\) is the degree loss and \(L_0,L_1\) are the indices on the two children. The index L is the **last power at the minimum coefficient order** in the moment calculation. It is nonnegative. At depth zero L is zero. The child indices sum to at most \(L+1\), because degree cannot increase in total.

A [general polynomial lemma](NoSingle.lean) excludes \(\delta=1\). So if both children have positive index and \(L\le3\), the loss is zero or two. The dangerous transition for a parent with \(L=3\) is a child with index zero. It can leave room for a loss of three, or for the other child to reach index four. We check that transition directly. Section 4 also handles the possibility \(L=2,\ L_0=L_1=0\).

## 2. Why a zero index needs a small address

Write \(\rho(a)\) for the number of ones in the binary expansion of a. We use the bounds
\[
 L\le\rho(a),\qquad \mu\le d\rho(a),\qquad
 L=0\Longrightarrow a\le k\ \text{and}\ a\le d\rho(a).
\]
Here \(\mu\) denotes the minimum moment order. For a = 0 the weight at zero is 1 and all three claims follow immediately.

For \(a>0\), let \(w_j=(-2)^j\binom kj\), including zero for \(j>k\). In moment \(\ell>0\) the order of an outside contribution is
\[
 v(w_j)+\ell(d-v(a-j)).
\]
There is at most one relevant candidate for each one-bit q of a. It is \(i=a\bmod 2^q\), if \(i\le k\). Its slope is \(d-q\). The lowest one-bit gives \(i=0\), of intercept zero.

To verify the reduction, take \(q=v(a-j)<d\) and \(i=a\bmod 2^q\). If \(j>i\), the identity
\[
 \binom kj\binom ji=\binom ki\binom{k-i}{j-i}
\]
gives \(v(w_j)\ge v(w_i)+j-i\). Indeed \(j\equiv i\bmod 2^q\) and \(0\le i<2^q\), so \(\binom ji\) is odd by expanding \((1+X)^j\) modulo two. If bit q of a is one, i is the candidate at that bit. If bit q is zero, i either equals a or is the prefix at a higher one-bit. In the latter case its slope is even smaller. Thus every discarded contribution is strictly above a candidate or above the order of the constant \(w_a\).

Among B lines of distinct positive slopes, some power from 1 through B has a unique least line. Every tied minimum permanently eliminates at least one of the lines from future minima. At a unique minimum, either the constant already beats it or the winning term cannot cancel. All later terms have greater order than that minimum or than the cheaper constant. Thus \(L\le B\) and \(\mu\le dB\) by comparison with the line of intercept zero. Here \(B\le\rho(a)\). At L = 0 the constant must be nonzero and \(a\le v(w_a)=\mu\), proving the address bound. [Generic Lean argument](MomentBound.lean).

A useful consequence is that for \(d\ge6\), the right child can never have index zero. Its address is at least \(2^d>(d+1)^2\), and it has at most \(d+1\) one-bits. In particular **a left turn cannot increase L** at these depths.

## 3. How finitely many tests cover infinitely many k

For a proposed minimum order m, work modulo \(2^{m+1}\). For \(0\le i\le m\) put
\[
 t_i=\min(d,v(a-i)),\quad h_i=d-t_i,\quad
 Q_i(T)=\frac{a-i}{2^{t_i}}+2^{h_i}T .
\]
Use \(v(0)=+\infty\). Each \(Q_i\) is primitive. The [product checker](parity_check.py) computes
\[
 G(T)=\sum_{i=0}^{m}w_i\,2^{h_i}\prod_{0\le j\le m,\ j\ne i} Q_j(T).
\]
It checks that the common order is exactly m and that the degree after removing it equals \(\#\{i\le m:h_i=0\}-1+L\).

Why stop at m? Every later summand contains \(2^i\) for \(i>m\). Only multiplication by the later primitive factors survives. Interior factors contribute exactly one degree and outside factors contribute zero. These contributions cancel from the formula for L. When \(k<m\), the extra terms already have zero weights and the same argument removes the extra factors. For a power \(T^j\), at least j distinct slopes must be selected. The sum of the j smallest \(h_i\) bounds its order from below. The checker omits it only when that sum exceeds m.

Now write \(k=b+t2^e\), \(0\le b<2^e\), and put \(\Delta f(k)=f(k+2^e)-f(k)\). Vandermonde gives
\[
 v(\Delta w_i)\ge e+i-\lfloor\log_2 i\rfloor \quad(i\ge1),
 \qquad
 v(\Delta^2 w_i)\ge 2e+i-2\lfloor\log_2 i\rfloor \quad(i\ge2).
\]
The weight at zero is constant and the weight at one has second difference zero. The second inequality follows by taking Vandermonde differences twice. Each varying binomial factor costs at most \(\lfloor\log_2 i\rfloor\) bits.

Each coefficient of G is a linear combination of the weights with index-i multiplier divisible by \(2^{h_i}\). If every first bound plus \(h_i\) exceeds m, one sample at b suffices. If every second bound plus \(h_i\) exceeds m, two agreeing samples at b and \(b+2^e\) suffice. The second difference vanishes at the required precision everywhere, so the first difference stays zero. [Lean proofs for linear combinations](SecondChange.lean).

The [proposer](parity.py) uses geometric series to find classes. The checker takes these classes as suggestions, tests the integer product on them, and checks exact coverage by reversing the additional bits into contiguous intervals. The two programs share the proposed classes. They use different coefficient calculations.

## 4. The finite reachability check

Read this section as a description of which numerical facts must be checked, including what justifies each omission.

1. [Joint check](shallow.py) both children together for depths 0 through 5. All 385 joint classes lose zero. This covers the exceptional small addresses where both children could conceivably have index zero.
2. At depths 1 through 10 enumerate every address. Check the index is at most three. For an index-three parent check that neither child is zero. The separate verifier starts following all index-three cases at depth 10 when it enters the next stage.
3. From depth 10 through depth 72 retain every index-three case, and every index-two case with \(a\le72\rho(a)\). Check both children of each retained three, rejecting a zero child or an index above three. For each retained two check its left child. Check the right child for a new three whenever the left is zero.
4. Why are these the only needed transitions? The left index cannot increase. The right child can first reach three from a two only if the left index is zero, which requires \(a\le72\rho(a)\) during these steps. Every new right address is at least 1,024. For \(a\ge1024\), \(a>72(\lfloor\log_2 a\rfloor+1)\), first at ten bits of exponent and then by doubling. A skipped one therefore cannot later feed an unrecorded three. An index two outside the retained set also cannot produce a three before depth 72.
5. At depth 72, keep the 114 remaining classes with L = 3 on 54 addresses. For addresses below \(2^{72}\) all later bits are zero. Follow those left children, rejecting a zero and dropping any class whose L falls below three. The right child is automatically positive by the size bound. At depth 80 the list is empty. No further left turn can raise L.

| Depth | Addresses still at L = 3 in the low-address search | Classes |
| ---: | ---: | ---: |
| 72 | 54 | 114 |
| 73 | 29 | 62 |
| 74 | 17 | 36 |
| 75 | 10 | 22 |
| 76 | 5 | 10 |
| 77 | 2 | 4 |
| 78 | 2 | 4 |
| 79 | 1 | 2 |
| 80 | 0 | 0 |

The [integer-product run](../../receipt-archives/2026-12-22-room-a-stripes/parity-verified/parity-products.json) checked 57,075 single-sample and 25,327 double-sample cases. The [proposal log](../../receipt-archives/2026-12-22-room-a-stripes/parity-verified/parity-classes.json) has 46 more classes because it checks the depth-10 triple transitions twice. The verifier checks them once. The [shallow totals](../../receipt-archives/2026-12-22-room-a-stripes/parity-verified/parity-shallow.json) are separate.

## 5. Why the range is much larger than the search

At \(a\ge2^{72}\) the left child cannot have index zero if \(k<2^{72}\), since that would require \(a\le k\). It also cannot have index zero for \(d\le2^{64}\), since
\[
 (d+1)(\lfloor\log_2 a\rfloor+1)<a.
\]
Check this at \(a=2^{72}\). The left side grows by at most one extra factor of \(d+1\) added per bit of a, while the lower bound on a doubles. The right child is already excluded at \(d\ge6\).

Start at \(L=0\) at the root. A child of an index at most two has index at most three. A three cannot have a zero child anywhere in the stated range by the preceding argument. Both its children therefore have index at most three as well. This proves the cap inductively. At depths at least six a parent of index at most two loses at most two because the right child is positive. A three loses at most two because both children are positive. Together with the shallow check and the no-single lemma this gives exactly the local alternatives claimed above. [Lean inference](ParityLogic.lean).

## 6. The remaining issue for distinct roots

If disks of degree at least two persist to arbitrary depth d, some centre at each such depth makes both the polynomial and its derivative divisible by \(2^d\). This follows from the first two Taylor coefficients since the last minimal index is at least two. Compactness of the binary integers then gives a common zero of the polynomial and its derivative. Conversely, in the absence of a multiple root some finite level has only degree-zero and degree-one disks. Those count distinct roots exactly. [ThinLevel](ThinLevel.lean) proves this reduction.

At that level, adding the even local losses proves parity of the distinct deficit. [EvenConditional](EvenConditional.lean) shows that an odd deficit would require a multiple binary root. [AlwaysSimple](AlwaysSimple.lean) rules out such a root. [Stripes.Phase.even_of_evidence](FiniteCriterion.lean) combines both steps under the explicit symbol and coverage hypotheses.

## Unresolved

The finite check leaves open a three-degree or larger local loss beyond both range limits. Replaying the two readers checks the conditional Lean proofs. The coverage calculation and its application remain external to Lean.
