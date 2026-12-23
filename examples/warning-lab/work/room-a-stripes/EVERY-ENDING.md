# Almost certain at every ordinary allowance

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [22 trillion levels](PLATEAU.md) · [Frequency](FREQUENCY.md) · [Map](MAP.md).

[Lean inventory](EndingAudit.lean) · [Replay by both readers](../../receipt-archives/2026-12-22-room-a-stripes/EndingAudit.json) · [Try 32 endings](stripes.html).

**General finite theorem in Lean, with a written probability argument for review.** Pick *any* ordinary allowance b and let \(h=b-R(b)\) be its exact number of missing distinct roots. Take longer and longer strings of low bits from b, including the leading zeros as they become necessary. Ask what the other allowances matching those bits lose.

* Under independent fair higher bits the probability of exactly h missing places tends to one. The convergence is faster than any fixed exponential in the number of bits read.
* The same claim for the lower limiting proportion of ordinary allowances uses the [first-representative estimate](NATURAL-TAIL.md). It does not require the proposed proof of an ordinary limit.
* Every finite string still allows arbitrarily many further losses.

In particular **any exact deficit that occurs once has positive fair-bit probability**. Subject to the first-representative argument, it also has positive lower natural density. This includes any hypothetical odd deficit. No choice of b, search result or assumption on the parity of h is needed.

## 1. Find a depth at which the small addresses are quiet

Write \(P_b(X)=b!\sum_{j=0}^b\binom Xj\). Let \(Q_b\) be the [finite horizon](FiniteCriterion.lean), and choose \(c_b\ge1\) with \((b+1)!<2^{c_b}\). For each \(s\ge50\) put
\[
 D=Q_b+c_b+(b+1)s,\qquad E=D^2+1 .
\]
At depth D all local degrees for b are at most one, since this holds at the horizon and degrees can only decrease on a path. The total loss by that level equals h. For \(0\le a<2^s\),
\[
 0<P_b(a)\le (b+1)!(a+1)^b < 2^D .
\]
Indeed each binomial counts subsets, bounded by the number of ordered lists with repetitions, with the empty subset included. A positive-degree term of \(P_b(a+2^D X)\) has coefficient divisible by \(2^D\). The constant has smaller order. Thus **every** such low address has normalized degree zero.

The [index](PARITY.md) is the degree plus one minus the sample count. Consequently it is at most two everywhere at depth D and at most one below \(2^s\).

[QuietEnd](QuietEnd.lean) checks the size and index bounds. [Stripes.Frequency.automatic_scale](ThinPrice.lean) checks this choice of parameters, including \(b<2^e\) for all \(e\ge E\).

## 2. Transfer without a bound on the new allowance

If \(k\equiv b\bmod 2^E\), all indices at all addresses through depth D are unchanged. Indeed at depth d the first surviving moment has order at most \(d\rho(a)\le D^2\) by [the one-bit argument](PARITY.md). For every \(j\ge1\) the change in \((-2)^j\binom{k}{j}\) has order at least \(E+j-\lfloor\log_2 j\rfloor\) by [Vandermonde](StripeCongruence.lean). The zeroth weight is constant. Every multiplier in the moments is integral. This preserves the complete first nonzero layer and its last index, including at a formerly empty disk.

Because a split loss is \(1+L-L_0-L_1\), the total loss through D is still **exactly h**, even though the degrees and sample counts may have changed. The new k can be arbitrarily large. The two terminal index bounds still hold. This is the general, less economical version of the transfer in [FourPlateau](FourPlateau.lean).

The [Lean proof](CylinderFlow.lean) takes a finite route independent of the moment formula. It appends the indices from b + 1 through k to the original interpolation polynomial with zero weights. Each extra factor adds one degree at exactly the same addresses where it adds one sample. Its common order is charged to the base product. [The growth estimate](LowAddresses.lean) leaves at most \(v_2(b!)+d(d+1)/2\) additional powers of two to protect. The extra d powers in the sufficient condition
\[
 e>v_2(b!)+D(D+1)/2+D
\]
cover the denominator of any one factor. Vandermonde now permits changing all the weights to those of k without changing the normalized degree at any depth through D. [EveryEnding](EveryEnding.lean) proves agreement through D, the lower bound on the final deficit, and that every strict change requires a new large seed before the actual horizon. The square choice of E implies the displayed sufficient condition.

## 3. Bound a later change

From depth D on, a seed is an index-two parent with left index zero. Until such a seed occurs neither index bound can fail and no loss can occur. Indeed at every step the right index is positive, the left cannot increase, and the right address is at least \(2^D\). The balance rule excludes a loss of one. Thus the [same two-index argument](Distant.lean) works with s in place of 50. Any new loss needs a seed with address \(a\ge2^s\).

For \(r\ge s\) use the parity-disk cover of [section 5](FREQUENCY.md) with
\[
 m_r=2^{\lfloor r/2\rfloor}+8r
\]
additional bits. It is valid because
\[
 (1+3r+2rm_r)(r+1)<2^r .
\]
For example \(8r\le 2^{\lfloor r/2\rfloor}\) and \(5r(r+1)<2^{\lceil r/2\rceil}\) by checking 50 and 51 then stepping by two. The same degree bound \(2r\) works for both parities. Thus among all allowances the probability of a seed anywhere in the block \(2^r\le a<2^{r+1}\) is at most \(2r\,2^{r-m_r}\). [ThinPrice](ThinPrice.lean) checks the growth inequality, required order for any change, and polynomial cover under the stated hypotheses. The passage to the polynomial for each a and the probability calculation are written arguments.

For any e with \(E\le e\), condition on the low e bits of b. Denote the cumulative loss over all finite levels by Z, allowing infinity for an infinite string. For ordinary inputs it is exactly the deficit by [the root law](ROOT-LAW.md). With independent fair higher bits we obtain
\[
 0<\Pr(Z>h\mid k\equiv b\bmod 2^e)
 \ \le\ 2^e\sum_{r\ge s} 2r\,2^{r-m_r}
 \ \le\ 4s\,2^{e-7s-2^{\lfloor s/2\rfloor}}. \tag{1}
\]
The lower inequality follows from [unboundedness in every class](Unbounded.lean) and a finite-depth witness. No lower deficit than h is possible here. A cylinder for a fair infinite string is interpreted through the locally constant finite tests, as in [the continuing-branch note](CRITICAL-BRANCHES.md).

Take s maximal with \(D^2+1\le e\). For large e this gives \(s=\sqrt e/(b+1)+O_b(1)\). Therefore the last bound is smaller than \(2^{-A e}\) eventually for every fixed \(A>0\). This works for **every sufficiently large e**, since the conditional cost used e itself.

## 4. Which conclusions transfer to ordinary integers?

For each fixed e and s the [ordinary prefix argument](NATURAL-TAIL.md) applies to the same seed estimate. Below \(2^{m/2}\) the number of residue classes stays at most \(4r\) per address, independent of the width \(m_r\). Their extra first members cost \(O(m2^{m/2})\). At larger addresses assertion (1) of that note gives \(o(2^m)\) even without restricting k to our class. Divide by the limiting relative size \(2^{-e}\) **after** taking the prefix limit superior. This gives the upper bound in (1) for the upper limiting proportion of exceptions inside the class.

Fix any e making this upper bound less than one. Then the ordinary lower density of the exact deficit h is positive. Conversely, a finite exact value h for an infinite string that eventually has no more losses need not by itself exhibit a natural representative. If the [proposed tail convergence](CRITICAL-BRANCHES.md) holds, a value with positive probability must occur for some ordinary allowance by convergence of the distributions. Under that additional argument the positive-probability values are exactly the attained values.

## Unresolved

The implication from the ordinary first-representative bound is separate from the fair-bit proof. The general estimate here is inefficient for a specific large b. The [52-bit calculation](PLATEAU.md) saves a great deal of precision there. It remains open which exact deficits beyond 0, 2 and 4 occur.
