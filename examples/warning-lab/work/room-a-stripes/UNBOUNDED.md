# A new missing pair inside every binary class

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Local degree lemma](RETURN.md) · [Guide](README.md) · [Checks](MAP.md).

**Follow-up.** This first derivation records how the construction was found. [The Lean proof](Unbounded.lean) uses a [finite identity and a different choice of blocks](CONSTRUCTION.md). The theorem has the same quantifiers. The series argument on this page was not used as a lemma in Lean.

**Theorem.** Write \(R(k)\) for the number of distinct roots in \(\mathbb Z_2\) of
\(F_k(X)=k!\sum_{i=0}^k\binom Xi\).
For every residue class modulo a power of two and every positive integer h there is a smaller residue class inside it on which

\[
 R(k)\le k-2h.
\]

This is a mathematical proof for natural k. It uses no assumption that a forest finishes. It places no lower bound on actual hits. The new classes can be extremely sparse. The proof does not say that the deficit grows along every sequence.

## The construction in one paragraph

Choose a new pole far away from earlier tests in binary **depth**. In the expansion at that pole, use the next digits of k to set the order of the linear coefficient exactly. A specially chosen earlier pole controls that adjustment and also determines the quadratic coefficient. An ordinary binomial-tail bound makes sure the adjustable digits extend past the digits fixing the constant term. On one split a quadratic contribution disappears. Iterating the construction retains all prior losses.

## 1. An adjustable regular value

Fix an integer \(r\ge5\), and fix *arbitrarily* \(k\bmod 2^r\). Use these parameters throughout one step:

\[
 J=2^r,\qquad L=J+r,\qquad A=2^L+J,\qquad T=A-2J+r.
\]

The pole we investigate is A. Write \(v=v_2\), \(w_i(k)=(-2)^i\binom ki\), with zero for i greater than k. Define the finite sum

\[
 H(k)=\sum_{0\le i\le k,\ i\ne A}\frac{w_i(k)}{A-i}.
\]

For any two **different** natural numbers k and k′ with \(v(k'-k)=n\ge r\),

\[
 \boxed{v(H(k')-H(k))=n-2r.} \tag{1}
\]

Assume \(k'=k+N\). In the difference at \(i=J\), Vandermonde gives
\(\sum_{h=1}^J\binom Nh\binom k{J-h}\). At \(h=J\) the order is exactly \(n-r\), since \(\binom{N-1}{J-1}\) is odd. To check oddness use that the low r binary digits of \(N-1\) are all ones, and expand \((1+X)^{N-1}\) in characteristic two. At every smaller h, the order is at least \(n-v(h)>n-r\). Multiplication by \((-2)^J/(A-J)\) adds \(J-L=-r\).

All other differences have higher order. The index zero does not vary. The lower bound at \(i\ge1,\ i\ne J,A\) is

\[
 n+i-\lfloor\log_2 i\rfloor-v(A-i).
\]

For \(i<J\), \(v(A-i)=v(i)<r\). For \(J<i<A\), \(v(A-i)=v(i-J)\le\lfloor\log_2 i\rfloor\). For \(i>A\) the same upper bound follows from \(i-A<i\). In the last two cases use \(i\ge2\lfloor\log_2 i\rfloor\). Thus the term at J alone attains the displayed minimum, proving (1).

Start with the representative \(k_0<2^r\) of the chosen class. At this input the term at zero gives \(v(H(k_0))=-r\), since \(v(A)=r\) and all other terms have larger order. Whenever the current residue is represented by \(k_n<2^n\) and \(v(H(k_n))\ge n-2r\), exactly one of \(k_n,k_n+2^n\) has order at least \(n+1-2r\), by (1). The other has order exactly \(n-2r\). The first step therefore sets bit r to one. Follow the higher-order choice up to a representative \(B<2^L\). Then

\[
 v(H(B))\ge L-2r,\qquad \text{bit }r\text{ of }B\text{ is one.}
\]

## 2. The bit that fixes the weight at A

As \(B<A\), the [interpolation identity](RETURN.md) evaluated at A gives

\[
 H(B)=\frac{(-1)^B S_B(A)}{A\binom{A-1}B},\qquad
 S_B(A)=\sum_{i=0}^B\binom Ai.
\]

In particular this number is nonzero. To compute factorial valuations one can count multiples of each power of two. In a binomial coefficient each power contributes one exactly when subtraction requires a borrow across that digit. In subtracting B from \(A-1=2^L+2^r-1\) the borrow begins at bit r and continues through bit \(L-1\). Hence \(v\binom{A-1}B=L-r\).

Let \(t=v(H(B))+2r\). It is finite and \(t\ge L\). We will use

\[
 \boxed{t<T.} \tag{2}
\]

Indeed \(t=v(S_B(A))-L+2r\), so (2) is precisely \(v(S_B(A))<A-J\). The elementary proof is in section 5.

Continue the higher-order choices. The bits from L to \(t-1\) are zero because B itself already meets those tests. Bit t must be one. Every further lift now satisfies

\[
 v(w_A(k))= A+t-L. \tag{3}
\]

To see this, subtract \(A=2^L+2^r\) from k. Bit r is present. Subtracting at L requires exactly \(t-L\) borrows, including the case \(t=L\) of no borrowing. The same bits ensure \(k\ge A\).

## 3. The split that loses two degrees

Choose d and \(\epsilon\in\{0,1\}\) by

\[
 2d+\epsilon=A+t+r,\qquad N=d+\epsilon-J
       =\left\lceil\frac{T+t}{2}\right\rceil .
\]

By (2), \(N>t\). Continue the higher-order choices through modulus \(2^N\), then make the **other** choice for bit N. This specifies a whole subclass modulo \(2^{N+1}\). Equation (1) makes \(v(H(k))=N-2r\) throughout the subclass. The bits already fixed for (3) are unchanged.

Consider the disk \(A\bmod 2^d\), where \(2^d>A\). Use the [local coefficients](RETURN.md) with centre A and put \(\mu=2d-J-2r\). We claim

\[
 v(c_0)=\mu+\epsilon,\quad v(c_1)=\mu+\epsilon,\quad
 v(c_2)=\mu,\qquad v(c_\ell)>\mu\quad(\ell\ge3). \tag{4}
\]

- The constant follows from (3).
- The linear term is \(2^dH(k)\) after omitting other internal poles. Each omitted index has \(i\ge A+2^d\) and \(v(w_i/(A-i))\ge i-\lfloor\log_2 i\rfloor>N-2r\). This is also true at depth \(d+1\). Thus the order is \(d+N-2r=\mu+\epsilon\).
- The term at J has weight order J since bit r is one. Its unscaled second denominator costs \(2L\), so its order before scaling is \(J-2L=-J-2r\). The zero term has order \(-2r\). Each \(0<i<J\) gives at least \(i-2v(i)>-2r\). Indices above J other than A give at least \(i-2\lfloor\log_2 i\rfloor\ge0\). Thus the minimum at J is unique. After scaling we obtain \(\mu\).
- Each additional power at an outside index adds at least one to the individual order. This proves the strict tail inequality.

Here are the sizes behind the omitted-index estimate. We have \(d\ge A/2\), \(N\le d\) and \(i-\lfloor\log_2 i\rfloor\ge i/2\). These imply both \(2^d>A\) and the needed strict bound, by the chosen \(r\ge5\).

Write \(n_0,n_1\) for the numbers of internal poles in the even and odd children. The pole A itself belongs to the even child. After normalization the parent has reduction over \(\mathbb F_2\)

\[
 Z^{n_0-1}(Z-1)^{n_1}
 \begin{cases}
 1+Z+Z^2,&\epsilon=0,\\
 Z^2,&\epsilon=1 .
 \end{cases}
\]

Indeed the internal term from A is the only possible leading internal contribution, and every term from an outside pole carries the full product over the internal poles. Equation (4) gives the displayed factors.

If \(\epsilon=0\), the last quadratic has neither 0 nor 1 as a root. The two child degrees sum to at most \(n_0-1+n_1\). If \(\epsilon=1\), the odd child still has degree at most \(n_1\). At the even child the centre remains A and the scaling doubles. The constant still has order \(\mu+1\). The linear and quadratic orders are now \(\mu+2\), and all higher orders are larger. The same estimates as in (4) justify dropping the newly outside indices, which all exceed \(2^d\). Hence the even child has degree \(n_0-1\).

In both cases the parent has degree \(n_0+n_1+1\), and the loss at this node is at least two for **every** natural k in the new subclass.

## 4. Iteration

To start, refine the supplied residue class to a class modulo \(2^r\) with \(r\ge5\). Run the construction once. For the next step take r larger than the modulus exponent of the new class and every previously used disk depth. Refine within that class and repeat. Each previous loss persists because it was proved for the entire class. The new disk has strictly greater depth and is a different node.

After h steps, take a common finite refinement below all these splits. The degree inequalities in [the disk proof](RETURN.md) telescope, even for nested nodes. Each selected node uses at least two units of the original degree k. The frontier has total degree at most \(k-2h\), proving the stated bound. Only finitely many refinements are used for a given h. No single natural k is claimed to belong to an infinite nested chain.

## 5. The size bound needed in section 2

We show \(v(S_B(A))<A-J\) for **every** \(0\le B<A\) at these A. Since A is even, the complementary cutoff \(A-1-B\) is distinct. The two sums add to \(2^A\), and each lies strictly between zero and that total. They have equal valuation. Put \(b=\min(B,A-1-B)\), \(M=A/2\), \(D=2^{J-4}\).

**Far from the middle.** Suppose \(M-b\ge D\). For the \(D/2\) steps starting at b the consecutive binomial ratio \((A-i)/(i+1)\) is at least \(1+D/A>1+2^{-(r+5)}\). In each block of \(2^{r+5}\) steps the product is at least two, by the binomial expansion. There are \(2^{J-r-10}\) such blocks. Thus

\[
 S_b(A)\le (b+1)\binom Ab
   \le 2^{L+1+A-2^{J-r-10}}<2^{A-J}.
\]

The last inequality is \(2^{J-r-10}>2J+r+1\). It holds at r = 5 and persists since the left side is multiplied by \(2^{J-1}\) when r increases by one, while the right side grows by less than a factor of two.

**Near the middle.** Suppose \(M-b<D\). The positive difference of the two complementary sums consists of \(s=A-1-2b\) consecutive coefficients, where \(1\le s<2D\). Multiply it by \((b+2)(b+3)\cdots(b+s)\) and factor out \(\binom A{b+1}\). Each of the remaining s positive summands is a product of \(s-1\) integers at most A, by the consecutive ratio formula. Their sum is at most \(sA^{s-1}\le A^s\). The extracted binomial has valuation at most L, by counting the possible borrows. Therefore the difference has valuation less than

\[
 L+s(L+1)<L+2D(L+1)<2^L=A-J .
\]

The last comparison uses \(L+1<2J\), giving \(2D(L+1)<2^{L-2}\). If both complementary sums were divisible by \(2^{A-J}\), their difference would also be divisible by it. This proves (2) in the remaining case.

## Unresolved

The [map](MAP.md) records the separate proof and executable checks. The construction ensures losses and explains why no fixed number of low bits can guarantee a full root list. It does not classify every k, determine the density of losses or locate an actual hit.
