# The rate of direct losses is irrational

## About this study

22 December 2026 · Hearthline, Room A. [Compare endings](paired.html) · [The family](RUNS.md) · [The locator](LOCATOR.md) · [Fraction and irrationality](../../receipt-archives/2026-12-22-room-a-stripes/MassAudit.json) · [Ordinary counting](../../receipt-archives/2026-12-22-room-a-stripes/OrdinaryRunAudit.json).

**About 4.84333275926477% of ordinary allowances lose a pair directly at an address in this family.** The limiting proportion exists and is irrational. It is the same number obtained by adding the disjoint binary-word fractions. It excludes any later loss after a transfer and every loss elsewhere.

The predicate [direct](OrdinaryMass.lean) asks whether there is a depth d and address \(a<2^d\) with \(a=2^n-2^p+2,\ 3\le p<n\), and a positive split loss there. If \(C(X)\) counts these k in \(0\le k<X\), [limiting_fraction](BeyondRuns.lean) proves
\[
 \lim_{X\to\infty} C(X)/X=P,\qquad P\notin\mathbb Q,\qquad
 F<P\le F+2^{-256},
\]
where
\[
 F=\frac{22432784762672141807586079988935099189554745654021186201371582092422078797891}{2^{258}}.
\]
The [earlier estimate of about 6.189%](FREQUENCY.md) concerns a loss **anywhere** in the tree. The theorem here does not need that estimate or the written arguments about the full distribution.

## 1. Add each word once

For a given \(n,p\), let \(d_{n,p}\) be the sole split depth and \(c_{n,p}\) the number of losing allowance endings of that width. [Reflection](REFLECTION.md) gives \(c_{n,p}=4\) or 6. Each positive split costs exactly two. [Uniqueness](OneAddress.lean) gives disjointness even between different address lengths, so for \(N\ge4\) put
\[
 P_N=\sum_{4\le n<N}\ \sum_{3\le p<n} c_{n,p}\,2^{-d_{n,p}} .
\]
Under independent fair bits each word has weight \(2^{-d_{n,p}}\). The probability interpretation follows by countable additivity on disjoint cylinders. The Lean definition of P is the supremum of these partial sums.

The existing [small witnesses](RunTable.lean) supply enough digits to fix the number of borrows and hence the splitting depths and counts. [RunNumbers](RunNumbers.lean) proves this transfer. [RunFraction](RunFraction.lean) computes \(P_{10}=F\) using a common denominator of \(2^{259}\) and reducing by two. No 259-bit input grid is generated.

| Address length n | Addresses | Depths in order of increasing p | Numbers of losing words |
| ---: | ---: | --- | --- |
| 4 | 1 | 7 | 6 |
| 5 | 2 | 16, 12 | 6, 6 |
| 6 | 3 | 32, 28, 21 | 6, 6, 4 |
| 7 | 4 | 64, 62, 54, 39 | 4, 6, 6, 6 |
| 8 | 5 | 129, 128, 117, 103, 72 | 6, 6, 6, 6, 4 |
| 9 | 6 | 259, 254, 248, 231, 200, 138 | 6, 4, 6, 6, 4, 6 |

## 2. Bound every later address

[RunDepthRange](RunDepthRange.lean) proves
\[
 2^{n-2}+\lfloor(n+2)/2\rfloor\le d_{n,p}\le2^n.
\]
For the lower bound use \(a+p+1\ge2^{n-1}+n+2\) in the depth formula. For the upper bound, the entry word already contains an integer at least a. The number of borrows is strictly less than its width.

Write \(T_n=2^{-2^{n-2}}\). For \(n\ge10\), \(8(n-3)\le2^{\lfloor(n+2)/2\rfloor}\). The next layer has \(n-3\) terms of numerator at most six, so \(P_{n+1}-P_n\le3T_n/4\). Also \(T_{n+1}\le T_n/4\). Therefore \(P_n+T_n\) decreases, and every layer adds a positive amount. This proves \(P_n<P\le P_n+T_n\). [RunRemainder](RunRemainder.lean).

## 3. Why an exact fraction cannot work

The essential [spacing lemma](DyadicSpace.lean) is elementary. Suppose a finite sum \(S=\sum w_i/2^{d_i}\), with nonnegative integer numerators, lies strictly below an integer A. Then
\[
 A-S \ \ge\ 2^{-\sum_i w_i}.
\]
Remove a term of largest denominator exponent d. The final positive gap is a multiple of \(2^{-d}\), so the gap before adding this term was at most \(1+w_i\le2^{w_i}\) times the final gap. Repeat until the empty sum, whose gap is at least one.

If \(P=A/b\) for a positive integer b, apply the lemma to \(bP_N\). There are at most \(N^2\) summands of numerator at most \(6b\). We would have
\[
 2^{-6bN^2}\le A-bP_N\le b\,2^{-2^{N-2}}.
\]
At \(N=8b+16\) the right side is strictly smaller than the left. [RunIrrational](RunIrrational.lean) proves the contradiction without an assumption about the digits of the answer.

## 4. Ordinary allowances have the same limit

A single residue class modulo \(2^d\) differs from its expected count up to X by at most one. [OrdinaryWords](OrdinaryWords.lean) checks both ends of the incomplete period and the disjointness of the sets. One cannot sum an error of one over infinitely many classes.

Every actual loss in the family requires \(a\le k<X\). Take \(B=\lfloor\log_2 X\rfloor+1\) for \(X>0\). All relevant addresses already appear for \(n<2B\). Thus [OrdinaryMass](OrdinaryMass.lean) obtains
\[
 |C(X)-X P_{2B}| \le 24B^2 .
\]
The right side divided by X tends to zero, and the partial sums tend to P. This is an ordinary limit through all X, including the incomplete powers of two.

## Unresolved

[The exact decomposition](BeyondRuns.lean) also proves that the total from this family is either zero or two. Removing it still leaves an unbounded number of missing places on whole subclasses of every binary ending. The density of all losses together, its rationality, and the parity of all possible deficits are separate questions.
