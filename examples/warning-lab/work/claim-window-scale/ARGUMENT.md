# From a multiplier to a one-bit address

[Guide](README.md) · [Proof map](MAP.md)

## 1. The count and its square approximation

The number of legal answers at row n and allowance k is $S_k(n)=\sum_{i=0}^{k}\binom ni$. The original fixed-width contract needs an additional warning bit exactly when $n>k$ and $S_k(n)=2^b$. We use the centered variable $x=2n-k+3$ and the earlier monic integer polynomial $P_k$ with $P_k(x)=2^k k!\,S_k(n)$.

Take $k=2m>0$ and index coefficients in descending degree. Put $D=4^m$. The previous construction gives an integral degree-m polynomial H with positive leading coefficient D such that $R=D^2P_k-H^2$ has degree less than m and is nonzero. Write $h=H/D$ for the monic fit. In the proofs, fractions are avoided by cross multiplication.

**What is the smallest integral multiplier of h?** The top m + 1 coefficients of the square already determine all m + 1 coefficients of the fit when its leading sign is fixed. At each stage the new unknown contributes twice the leading coefficient times itself, while all other terms are known. Cross-multiplying two proposed fits brings them to the same leading coefficient. Hence even a competing integral fit with positive leading coefficient s has to equal sh.

## 2. Odd m

Let $c_i$ denote the coefficients of $P_k$, and $q_i=i!h_i$. The following identity is the key to getting rid of the successive divisions by two.

$$
(n+1)!\,c_{n+1}=2\sum_{i=0}^n\binom ni q_i q_{n+1-i}\qquad(0\le n<m).
$$

To prove it, start with the ordinary square convolution and multiply by the factorial. Expand the resulting binomial row by Pascal’s rule. Reflect one of its two pieces to obtain the other. The implementation uses $Dq_i$ so the calculation assumes no integrality of q.

**Every $q_i$ is integral and is odd exactly for even i.** Compare with the indicator $e_i$ of even indices. On the right with e in place of q, the sum before doubling is zero for odd total index and $2^{n-1}$ for even total index with $n\ge1$. At $n=0$ the left side vanishes. At $n=1$ the original quadratic coefficient is odd because $6c_2=k(k-1)(23-k)$ and $k=2m$ with m odd. At $n=2$ the cubic coefficient is a multiple of eight. For $n\ge3$ the factorial is divisible by four. Thus both sides with the proposed indicators agree modulo four.

Only the term at i = 0 contains $q_{n+1}$. Earlier entries have the required parities by induction. Subtracting and cancelling the factor two proves $q_{n+1}=e_{n+1}+2z$ for an integer z.

Now multiply the whole polynomial h by $m!$. Terms before index m − 1 pick up a factor two from the two or more consecutive integers after i. The final term at index m is even by the parity law. The coefficient at m − 1 is $m q_{m-1}$, which is odd. It multiplies x. Therefore

$$m!h(x)\equiv x\pmod 2.$$

Since D is a power of two, the odd part of $m!$ cancels. The factor $2^{v_2(m!)}$ suffices. At any odd x the displayed identity forces that entire power of two to divide every successful multiplier. All centered inputs for even allowances are odd. One such row alone can rule out any smaller scale.

## 3. Even m

The leading falling product in the centered polynomial has factors $X+k-3-2i$ for $0\le i<k$. The remaining contribution is a multiple of $2k$. Moving from the first m factors to the second m translates each offset by $-2m$, divisible by four. Thus $P_k\equiv F^2\pmod4$ where F is the product of the first m factors.

Any integral candidate $F+2G$ has the same square modulo four. Suppose all earlier fitted coefficients are integral and agree with F modulo two. At the next slot choose an arbitrary coefficient agreeing with F modulo two. The square error at that slot is a multiple of four. The leading coefficient is one, so correcting the slot by half of that error preserves integrality and parity. This proves the fit is integral. Its least positive multiplier is one.

## 4. Zeros on the actual grid

Let $G$ be the gcd of $|H(2n-2m+3)|$ for $n=0,\dots,m$, and $t=v_2(G)$. The gcd is positive because H is nonzero and cannot vanish on this entire grid. Each forward difference lowers degree by at least one. If the first m + 1 values are all congruent to a fixed residue, the first m differences are zero modulo the same modulus. Induction and summation extend the congruence to every row. The initial gcd is therefore the exact common divisor of the full grid.

For odd m the result above gives $t=2m-v_2(m!)$, with the next bit one at every row. For even m, F is even at odd inputs, so $t\ge2m+1$. The finite-difference test also checks a stronger property. The valuation is exactly t at every row if the initial values are all $2^t$ modulo $2^{t+1}$. At m = 8, 9 and 10 those orders are 30, 11 and 27. At m = 10 the 27 replaces the initial lower bound of 21.

## 5. A large hit cannot sit near another with the same parity

Let M and A be the sums of the absolute coefficients of H and R. Let the leading term of R be $a x^{m-r}$, with $a\ne0$ and $r\ge1$. For $x\ge 6M+7A$ both H and R are within one sixth of their own leading term in relative error. The estimate follows by factoring out one fewer power of x from each nonleading term. Thus, for $y\ge x$,

$$
\frac{|R(y)|}{H(y)}\le\frac{49}{25}\left(\frac{x}{y}\right)^r\frac{|R(x)|}{H(x)}
<2\frac{|R(x)|}{H(x)}.
$$

A precision d is affordable if $2^d 7|a|\le 5Dx^r$. This ensures $2^d|R(x)|\le H(x)$. Write $\epsilon=1$ when a is negative and zero otherwise. If $S_k(n)=2^b$, the exact floor identity becomes

$$
\left\lfloor 2^d\sqrt{D^2 2^k k!\,2^b}\right\rfloor+\epsilon =2^d H(x).
$$

Indeed the integer under the square root after scaling differs from $(2^dH(x))^2$ by at most $2^dH(x)$, and the sign of R picks the side. The final d + t bits of the floor are all ones for a negative remainder or zeros for a positive remainder. A uniform exact grid valuation fixes the opposite bit immediately above them too.

Suppose a larger row has exponent $b+2g$. Its square root is multiplied by $2^g$. If $g\le d$, compare the first floor at precision g with the second floor at zero. For $d<g\le d+t$, remove g − d digits from the second floor. Since the later H is divisible by $2^{g-d}$, removing them preserves the same correction $\epsilon$, even when the floor is one below the multiple. In both cases we would have $H(y)=2^g H(x)$. It follows that $R(y)=2^{2g}R(x)$. That would multiply the preceding ratio by at least two. The strict inequality rules it out. Therefore

$$g\ge d+t+1.$$

## 6. Turn the exponent gap into a row gap

For $k\ge2$ and $n\ge k^2$ the proof gives

$$n^k\le 2k!S_k(n),\qquad k!S_k(n)\le 2n^k.$$

For the first bound, among ordered k-tuples at most $\binom{k}{2}n^{k-1}$ have a repeated entry. The code establishes the equivalent inequality by induction on the descending factorial. For the second, separate the last binomial term and use $n\ge2k$ to bound the rest inductively.

For a later row $n'<n2^w$, the ratio of the counts is strictly below $2^{kw+2}$. When their exponents have the same parity, the gap is even. Since k is even, the gap is at most kw. This contradicts the lower bound for $mw\le d+t$.

Choose a starting log-size v with $2^v\ge k^2$ and $2^v\ge6M+7A+2m$. Let a nonnegative price p satisfy $7|a|\le 5D2^p$. We can then take $d=vr-p$ when nonnegative. In particular for fixed m, v ≥ mw + C suffices for a suitable constant C. No candidate search or distribution hypothesis is used for this implication.

At 18 and 20 swaps r is one, the smallest prices are 68 and 77, and the existing lower cutoff for any new hit supplies v = 33,554,432. This gives 33,554,375 and 33,554,382 trailing ones respectively. The guaranteed band widths are the integer quotients by 9 and 10. The next widths fail this sufficient test. A claim that they exhaust all mathematically possible improvements would need another argument.

## Unresolved

The separation controls pairs. An isolated later hit could still pass it. The general binary-root classification, eventual signs and an explicit all-m formula for t are separate questions. The 16-swap study has a sharper specialized spacing estimate using a tighter bound on its residual.
