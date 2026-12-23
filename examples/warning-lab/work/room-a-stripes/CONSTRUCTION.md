# How to force another missing pair

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Statement](Unbounded.lean) · [Map](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

Pick a binary ending for the swap allowance. Ask for a million missing places. We prove that **some longer ending forces at least that many missing places for every allowance with that ending**. The proof does not require listing any of the roots. The longer ending can be unimaginably long.

There are two numbers to keep distinct. **k** is the allowance, whose low bits we choose. **X** is where we look for roots. We use different bits of X to keep the losses separate.

## 1. A fresh address for each loss

Use the [disk degree](RETURN.md) of the integer polynomial \(F_k=k!S_k\). Degrees add as upper bounds when a disk is split into its two children. A drop of two at one split leaves two fewer possible roots. The cleared polynomial and the interpolation polynomial differ only by an overall sign.

Fix \(k\bmod 2^r=b\), adding leading zero bits if necessary to start at \(r\ge5\). Put
\[
 J=2^r,\quad L=J+r,\quad A=2^L+J,\quad m=2A.
\]
Our split will be \(X\equiv A\bmod 2^d\) with \(d>r\). The first r bits of A are zero and bit r is one. The next round uses more than r fixed bits. Its new centre therefore has zero in bit r. The two regions are disjoint.

What remains is to make a single pair disappear while respecting b. We work with the interpolation polynomial through index m. The [exact extension](ExactSplit.lean) proves that its measured loss survives to the full degree once an explicit divisibility inequality is met.

## 2. A sum whose next bits we control

Let \(s=\{0,\ldots,m\}\setminus\{A\}\), \(w_i=(-2)^i\binom ki\), and
\[
 Q=\prod_{i\in s}(A-i),\quad D_i=\prod_{j\in s,\ j\ne i}(A-j),\quad
 R(k)=\sum_{i\in s}w_iD_i,\qquad V(k)=\sum_{i\in s}w_iD_i^2 .
\]
Here R denotes the integer sum. The root count appears only at the last step. Write \(v=v_2\), \(t=v(D_J)\), \(q=t+L=v(Q)\). The distinguished factor \(A-J=2^L\) makes J exceptional.

**Exact change.** If \(v(N)=n\ge r\), then
\[
 v(R(k+N)-R(k))=t+J+n-r.
\]
For the term J, the coefficient \(\binom{N}{J}\) has order \(n-r\) by multiplying by J. Its remaining factor \(\binom{N-1}{J-1}\) is odd. All the smaller positive terms in Vandermonde have at least one extra factor of two. For every positive \(i\ne J,A\), \(v(A-i)\le\lfloor\log_2 i\rfloor\). Indeed, A reduced modulo the first power of two exceeding i is either 0, J or A. Combining this denominator bound with the weight change from [section 4](RETURN.md) gives at least \(t+L+n\) for every competing term. The zero term is constant. [Proof](RegularShift.lean).

Initially \(v(R(b))=t+J\) from the term at zero. If the current target is matched through n input bits, exactly one of the two next bits matches one further output bit. Within the given low bits this is a **bijection at every finite precision**. [Permutation](BitLift.lean).

## 3. Make sure the other coefficient stays fixed

Follow the zero target up to L bits, obtaining \(B<2^L\) with bit r set. The interpolation identity yields
\[
 R(B)\,A\binom{A-1}B=(-1)^B S_B(A)Q .
\]
The factor multiplying \(R(B)\) has order L by [a unique term in Vandermonde](FixedOrders.lean). Consequently \(v(R(B))=t+v(S_B(A))\). Put \(u=v(S_B(A))-J+r\). We have \(u\ge L\).

We need \(u+2J<A+r\). Equivalently, \(2^{2^L}\) must fail to divide \(S_B(A)\). Here is the estimate used in [BinomialRoom](BinomialRoom.lean). It also works for many unrelated even binomial rows.

- Pair cutoff B with \(A-1-B\). Their partial sums add to \(2^A\), so divisibility of one would imply divisibility of both. Write the two cutoffs in increasing order as x and \(x+s'\). Even A ensures \(s'>0\).
- Take \(P=2^{J/2}\), \(M=3J\), \(g=2^L=P^2J\) and \(p=L+1\). If \(s'<4PM\), clear the denominators in the \(s'\) consecutive terms of the difference. The result is \(\binom Ax U\) with \(0<U\le s'A^{s'}\). The power of two dividing one binomial coefficient is at most A. The assumed divisibility therefore gives \(2^g\le AU\le A^{s'+2}<2^g\), since \(A<2^p\) and \(p(4PM+1)\le g\). [Short interval](CentralDifference.lean).
- If \(s'\ge4PM\), the next PM steps from x have binomial ratio at least \(1+1/P\). Every P steps at least double the starting coefficient. Then \(2^M S_x(A)\le(x+1)\binom A{x+PM}<2^{p+A}\le 2^{M+g}\), again a contradiction. [Long interval](FarGrowth.lean).

Now set \(2d+\epsilon=A+u+r\), with \(\epsilon=0\) or 1, and \(N=d+\epsilon-J\). The strict bound above ensures \(N>u\). Keep B through bit \(u-1\) and set bit u to one. The same low bits guarantee \(v(w_A)=A+u-L\) and \(v(w_J)=J\). Choose the remaining bits so \(R(k)\) has exact order \(t+J+N-r\). These properties persist on the entire new class modulo \(2^{N+1}\). [Simultaneous selection](PreservedBits.lean).

## 4. The finite quadratic identity

Write \(Z=2^d T\) and \(\Pi=\prod_{i\in s}(A-i+Z)\). Let \(\Pi_i\) omit i. For the interpolation polynomial \(P_m\) through index m, [clearing twice](ClearQuadratic.lean) gives exactly
\[
 Q^2P_m(A+Z)=
 (Q^2w_A+QR(k)Z-V(k)Z^2)\Pi+
 Z^3\sum_{i\in s}w_i D_i^2\Pi_i .
\]
The check on each term is just \((A-i-Z)(A-i+Z)=(A-i)^2-Z^2\). There is no infinite series in this proof.

Let \(\mu=2d-J-2r\). The three coefficient orders of the displayed quadratic in T are
\[
 2q+\mu+\epsilon,\quad 2q+\mu+\epsilon,\quad 2q+\mu .
\]
For the last one, J alone achieves \(v(V)=2t+J\). Every other term has higher order by the denominator estimate above. [Orders](QuadraticOrder.lean).

The product \(\Pi\) has order q and normalized degree zero, since \(2^d>A\) and \(i\le2A\). Each \(D_i\) and \(\Pi_i\) has order at least t. Hence the cubic remainder is divisible by \(2^{3d+3t}\), which contains **two extra powers of two** beyond \(3q+\mu\). The spare bit matters in the left child. [Error estimate](OutsideProduct.lean).

After dividing out the common power, the quadratic reduces to \(1+T+T^2\) for \(\epsilon=0\). Neither binary digit is a root. For \(\epsilon=1\) it reduces to \(T^2\). The right child then has constant reduction. On the left, substitute \(2T\). The constant has exactly one factor of two, and the other two terms have at least two. The left child also has constant reduction after removing that one factor. [Both cases](Paired.lean).

Thus the parent has degree two and both children degree zero at the cutoff. The base product contains at least \(q+d\) factors of two, and \(\mu+2\le m\) is precisely enough slack to use the extension argument on all three disks. [The drop is exactly two](ForcedPair.lean).

## 5. Repeat

[StackLoss](StackLoss.lean) assigns each forced pair to the side with a one at bit r of X. All future pairs are in the side with a zero there. Each step preserves the earlier low bits of k. Induction gives a single residue class with at least \(2h\) missing places for any prescribed finite h. [Unbounded](Unbounded.lean) transfers this to the original root set and supplies a member above every cutoff.

## Unresolved

This proves no finite bound on the deficit can depend solely on a fixed number of low bits. It does not settle how frequently a given deficit occurs, whether only even deficits are possible, or the total number of roots for an arbitrary k. No single k is claimed to have infinitely many missing places.
