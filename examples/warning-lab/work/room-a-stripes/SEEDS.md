# When a pair can disappear

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [The stripe family](RUNS.md) · [Follow an allowance](trails.html) · [Proof map](MAP.md) · [Counting checks](../../receipt-archives/2026-12-22-room-a-stripes/SeedAudit.json) · [Address checks](../../receipt-archives/2026-12-22-room-a-stripes/AddressAudit.json).

We can now test **one possible depth per ordinary address**. This gives an exact total under a check on the starting level and on the resulting finite list. If the second check fails, the first failure is a genuine transfer to index three. It is unsafe to keep counting all later entries as missing pairs.

## 1. Find the candidate

Write \(v=v_2,\ v(0)=+\infty\) and use the [relative index L](BRIDGE.md). A seed means \(a<2^d,\ L(a,d)=2,\ L(a,d+1)=0\). For each \(0\le a\le k\) form
\[
 w_j=(-2)^j\binom kj,\quad C=a+v\binom ka,\qquad
 H=\sum_{0\le j\le k,\ j\ne a}\frac{w_j}{a-j},\quad
 V=\sum_{0\le j\le k,\ j\ne a}\frac{w_j}{(a-j)^2}.
\]
Reject \(V=0\). Otherwise put
\[
 \beta=v(V),\qquad d=\left\lfloor(C-\beta)/2\right\rfloor .
\]
Keep the entry only if
\[
 d\ge4,\qquad a\le\operatorname{tri}(d+1),\qquad v(H)\ge C-d .
\]
Here \(\operatorname{tri}(t)=t(t+1)/2\). Lean clamps a negative numerator to zero before natural division. The minimum-depth test rejects it either way.

[locate](SeedOrders.lean) proves necessity without a cap on the tree. [seed_iff](SeedOrders.lean) proves sufficiency when the parent index at this depth is at most two. Indeed, after the [finite shortening](BRIDGE.md) the parent and its left child have just one sample. The first three relevant orders at the parent are \(C,\ d+v(H),\ 2d+\beta\). Going left adds 0, 1 and 2. A top square on the parent and a lone constant on the left require
\[
 2d+\beta\le C\le2d+\beta+1,\qquad d+v(H)\ge C .
\]
Conversely a cap of two on the parent also bounds the left index, so no higher power can win. These comparisons are sufficient.

## 2. Decide what happened on the right

At a seed only two outcomes remain:
\[
 2\to(0,1)\quad\text{loses two},\qquad
 2\to(0,3)\quad\text{loses zero}.
\]
The [no-single theorem](NoSingle.lean) excludes the intervening case. Put \(c=\min(k,\operatorname{tri}(d+1))\) and
\[
 P(Y)=\sum_{j=0}^c w_j\!\!\prod_{0\le i\le c,\ i\ne j}(a-i+2^dY),\quad
 h=\sum_{i=0}^c\min(d,v(a-i))+d+\beta .
\]
At a seed h is exactly the order of the common power in P. Then
\[
 \boxed{\text{loss two}\quad\Longleftrightarrow\quad
           2^{h+2}\nmid P(1).}
\]
In the primitive polynomial the highest odd coefficient is quadratic. On the right, translating by one preserves that leading unit and doubling the variable costs two powers of two there. If both degrees survive, the constant must be divisible by four. If neither survives, the minimum is strictly below two and the constant attains it. [ChildPrice](ChildPrice.lean) proves the evaluation test for any all-or-nothing child, and [fork](SeedFork.lean) applies it to the original split.

If \(d+v(H)=C\) or \(2d+\beta<C\), [forced_unit](SeedUnit.lean) proves loss two already at the first digit. This discharges the intended payment step of the [one-pair construction](ISOLATION.md) once competing addresses have been excluded.

## 3. Count a complete list

Choose a depth \(D\ge4\) and an ordinary cutoff \(0\le A\le2^D\). At depth D check that all indices are at most two, with indices at most one below A. Taking \(A=0\) omits the extra restriction. Keep just the candidates from section 1 with \(A\le a\le k,\ d\ge D\).

* If all pass the evaluation test, every entry really occurs. Each costs two. The final deficit is the loss already accumulated at D plus twice the list size. [total](SeedCount.lean) proves this identity.
* Otherwise choose a failed entry of least depth. It is reached with index two and transfers to a right child of index three, losing zero. [first_transfer](SeedList.lean) proves this and [no_transfer_iff](SeedList.lean) makes the cap equivalent to success of the list. Later candidates need fresh justification.

The induction is over the inspected levels. A first possible violation of the cap needs a seed. When the test pays, both children are again under the cap. The bound on small addresses is preserved on the left, while the right address is already at least A. The list is finite because every seed must sample an integer \(a\le k\), and its depth is unique.

In the setting of [PairStep](PairStep.lean), [isolation_iff](SeedIsolation.lean) is an equivalence between the previous CanIsolate hypothesis and finding a singleton list that passes the one evaluation. This eliminates the new allowance’s tree and horizon from that search. It retains the starting scale, congruence and existence quantifiers. It does **not** prove that a singleton exists for every starting allowance. The unrestricted list can be expensive at large k.

### Independent control

[The exact-sum test](seed_control.py) cleared denominators by the least common multiple of \(1,\ldots,k\) and its square. With \(D=4,\ A=0\), it found zero earlier losses for every allowance from 2 through 256. In [197 cases](../../receipt-archives/2026-12-22-room-a-stripes/seed-control.json) the formula produced a full count, matching every earlier total and loss location. In 32 cases the starting cap already failed. In 26 cases the procedure identified a first transfer and stopped the count there.

At \(k=14,\ a=10\), the orders are \(C=10,\ v(H)=6,\ \beta=-4\). The test gives \(d=7\) and a normalized right value of 2 modulo four, so the pair is lost. At 78 the same address has \(C=10,\ v(H)=4,\ \beta=-4\). It still qualifies at depth seven but now the normalized right value is zero modulo four. [The subsequent path](trails.html) is necessary. This is a direct control on the second digit in the criterion.

## 4. A stronger rejection test

Write \(r=\lfloor\log_2 a\rfloor\) for positive a. Bounding the second moment term by term gives \(\beta\ge-2r\). For \(j>a\) use \(2\lfloor\log_2 j\rfloor\le j\). Combining the bound with the candidate depth gives
\[
 2d\le C+2r,\qquad
 v(H)\ge\lceil C/2\rceil-r\ge \lceil a/2\rceil-r.
\]
The old estimate started at roughly \(a/(r+1)\). For the last test one may discard every term above a. Each has order at least \(j-\lfloor\log_2 j\rfloor\ge\lceil a/2\rceil\). [SeedFloor](SeedFloor.lean) proves these claims for the full sums.

Define an integer polynomial in the **allowance** by
\[
 P_a(Y)=\sum_{j=0}^{a-1}(-2)^j(a-j-1)!\binom aj
               \prod_{i=0}^{j-1}(Y-i).
\]
It evaluates to \(a!\sum_{j<a}w_j(k)/(a-j)\) at k. Thus every candidate satisfies
\[
 2^{g+T}\mid P_a(k),\quad g=v(a!),\quad T=\lceil a/2\rceil-r .
\]
Put \(f=a-1-r\). Each displayed coefficient multiplier is divisible by \(2^f\), since \(a-j-1<2^{r+1}-1\) has at most r ones. Equivalently \(g=f+z(a)\) where z counts the zeros in the ordinary binary expansion of a. [AddressDigits](AddressDigits.lean) uses the existing workshop [zero counter](../claim-window-cover/ZeroPlaces.lean). [AddressPolynomial](AddressPolynomial.lean) clears the denominators and proves the common factor bound.

For \(a\ge2\), on parity b the constant has order
\[
 c_0=v((a-1)!),\qquad c_1=v(a+1)+v((a-2)!).
\]
In \(P_a(b+2Y)\), the coefficient of degree i costs at least \(f+i\). Therefore the primitive degree is at most \(m_b=c_b-f\le r\). When \(c_b+s m_b<g+T\), at most \(m_b\) allowance words modulo \(2^{s+1}\) on this parity can work, simultaneously for every depth. [AddressCost](AddressCost.lean) · [AddressCover](AddressCover.lean) · [ValueCover](ValueCover.lean).

For even a both caps equal \(z(a)-v(a)\), the number of zeros before the trailing zeros. In particular **no seed at depth four or later can occur at an address consisting of a run of ones followed by a nonempty run of zeros**. This includes 12, 28 and 56. The [exclusion](AddressBlock.lean) concerns seeds. A different parent index is outside it.

## 5. Beyond the known four

Fix \(K=1\,082\,027\,908\,414\,798\). The [earlier result](PLATEAU.md) shows that any further loss on \(k\equiv K\bmod 2^{52}\) needs a seed at \(a\ge2^{50}\). Let \(B=11\,258\,999\,068\,000\) and \(s_r=B+8r\). For every \(r\ge50\),
\[
 (s_r+2)r<2^{r-1}.
\]
This leaves room in the test of section 4 for both parities. At most \(2r\) words of width \(s_r+1\) per address can qualify. The entire block \(2^r\le a<2^{r+1}\) therefore needs at most \(2^r(2r)\) words.

For \(r=50+i\), [budget](AddressBudget.lean) proves the stronger integer inequality
\[
 \#W_r\,2^{52+B+i+1}<2^{s_r+1}.
\]
Here \(W_r\) is one common cover independent of depth. [finite_cover](AddressBudget.lean) uses only \(i<N\) to cover every loss above four detected through the first N levels. [eventual_cover](AddressBudget.lean) supplies a witness for any ordinary allowance with final deficit above four.

**Fair-bit consequence, written measure step.** Conditional on those 52 bits, the probability of a loss above four at any finite inspection is strictly below \(2^{-11\,258\,999\,068\,000}\). Indeed each compatible word costs \(2^{52-(s_r+1)}\). Sum the preceding inequality over i, retaining the strict saving in the first block. The finite-depth inclusion extends to infinite bit strings because [a finite view is fixed by finitely many bits](BeyondView.lean) and only finitely many block widths occur at each depth. Match that many bits by an ordinary integer. Countable subadditivity completes the bound. The saved Lean theorem is the finite cover and integer inequality. This does not assert an ordinary asymptotic density or improve the deterministic 22-trillion-level waiting time. [Unboundedness](Unbounded.lean) still supplies whole classes with larger losses.

## Unresolved

The existence step in ArithmeticIsolation remains open in Lean. A general transfer may separate, lose later or encounter further seeds. An unconditional bound on the cost of evaluating the full candidate list, a complete rule for every transferred branch, and the parity of arbitrary totals are separate questions.
