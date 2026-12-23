# How a short interval rules out a whole family of hits

[Summary](README.md) · [Reader](index.html) · [Proof map](MAP.md)

## 1. The exact target

Write $S_k(n)=\sum_{i=0}^k\binom ni$, with positive k. A hit requires $n>k$ and $S_k(n)=2^b$. The earlier linear gap says a hit other than $2k+1$ satisfies $n>3(k+1)$.

For any natural s, put $A=2^s$. The principal new scale estimate is

$$
 L=\lfloor\log_2 n\rfloor+1\ \ge 2^{1928+242s}
 \quad\Longrightarrow\quad n\ge(Ak)^2=4^s k^2
$$

at every later hit. The same implication holds if the bit length of k meets that threshold, since $n>k$. For a requested fixed multiplier t, take $s=1+\lfloor(\lfloor\log_2 t\rfloor)/2\rfloor$ with level 1 at zero. Then $4^s>t$. See [MovingScale](MovingScale.lean) and [FixedTarget](FixedTarget.lean).

We first explain the proof for large k in a proposed narrow region $n<(Ak)^2$. At the end we remove the extra size conditions.

## 2. A common exponent puts restrictions on many primes

Let $C=\binom nk$ be the coefficient at the outside edge of the allowed subset sizes. The previous study proves the following facts, included in the pinned sources.

- For $k\ge16$ and $n>3k$, a true exponent satisfies $b+\lfloor n/k\rfloor<n$. Indeed $2^n S_k(n)\le2^k3^n$, and $3^5<2^8$.
- For a prime $p>k$ dividing C, write $n=jp+r$. Lucas’s formula gives $r<k$ and $2^b\equiv S_k(n)\equiv 2^r\bmod p$.
- Let d be the first positive return of powers of two to 1 modulo p. Then $d\mid p-1$ and $d\mid n-b-j$. To see the second condition, add $j(p-1)$ to r. It becomes $n-j$, which must give the same reading as b. The exponent bound keeps $n-b-j$ positive.

These are the only requirements on a proposed exponent used in the large-k contradiction. They can hold separately at different primes with different exponents. They must hold with a **single** b for a genuine hit.

Put $H=\lfloor\sqrt n\rfloor+1$ and $M=n-b$. Thus $n\le H^2\le4n$ and the proposed region forces $H\le Ak$. Use two cutoffs

$$
P=k\lfloor L/64\rfloor,\qquad Q=P 2^h,\qquad h=14+2s.
$$

Here $2^h=16384A^2$. The long-cycle calculation uses $J=\lfloor n/Q\rfloor$. Since $128P\ge Lk$, we have $128LJ\le k$.

## 3. The middle primes

A price $(R,q)$ means that for **any** interval of length t, the number of primes above q in that interval, multiplied by R, is at most $t+q$.

For $P<p\le Q$, fix the quotient $j=\lfloor n/p\rfloor$. The required remainder $r<k$ puts p in an interval of at most $\lfloor k/j\rfloor+1$ positions. The quotients run from $\max(1,J)$ through $\lfloor n/P\rfloor$. The sum of the interval lengths, before the extra one per interval, is bounded by $(h+1)k$. Set aside the first quotient and group the rest into h intervals whose endpoints double. Each costs at most k.

Assume $q\le k$ and $128(q+1)A^2\le L$. Then $(q+1)\lfloor n/P\rfloor\le k$. With $R=10(h+2)$ the price gives

$$10\,\#\{\text{middle primes dividing }C\}\le k.$$

[MiddleBand](MiddleBand.lean) checks the boundary quotient explicitly. [Scales](Scales.lean) converts this to the common budget.

### Two ways to obtain a price

The simpler argument takes $q=(2^{2R})!$. Every prime above q lies in a residue class coprime to q. For $d\mid q$, the number $\varphi(q)$ of such classes satisfies $\varphi(q)\le d\,\varphi(q/d)$. Sum over $2R$ dyadic groups of d, all divisors of q. Each group contributes at least $\varphi(q)/2$ to the sum of $\varphi(q/d)$. That sum over all divisors is q. Hence $R\varphi(q)\le q$. Cover the interval by complete periods and one last period. [SparsePanel](SparsePanel.lean) gives a finite, very expensive proof of the fixed-multiplier theorem.

The quantitative result uses a different price, **$q=2^{12R}$**. The next section derives it by a rational weighted sieve. The factorial is never evaluated in the quantitative route.

## 4. Why the weighted sieve works

Set $z=2^{4R}$ with $R\ge2$. Let $\mu$ denote the Möbius function and define

$$
T_0=\sum_{d\le z}\frac{\mu(d)^2}{d},
\qquad
w(a)=\sum_{\substack{j\le z\\a\mid j}}\frac{\mu(j)\mu(j/a)}{j},
\qquad
F(x)=\sum_{\substack{a\le z\\a\mid x}} a\,w(a).
$$

Indices in these sums are positive. Each prime greater than z has $F(x)=w(1)=T_0$. The score shown in the reader is $F(x)^2/T_0^2$.

Every positive integer is a square times a squarefree integer. Summing reciprocals and using $\sum_{j\le z}1/j^2\le2$ gives $\sum_{j\le z}1/j\le2T_0$. Conversely the first $4R$ dyadic groups each contribute at least one half to that harmonic sum. Hence $T_0\ge R$.

Take t consecutive positive integers. For a pair of divisors a and b, the count of multiples of their least common multiple differs from its average by at most one. Expand the sum of squares of F. The main coefficient of t is

$$
\begin{aligned}
\sum_{a,b\le z} w(a)w(b)\gcd(a,b)
 &=\sum_{d\le z}\varphi(d)
   \left(\sum_{\substack{a\le z\\d\mid a}} w(a)\right)^2\\
 &=\sum_{d\le z}\varphi(d)(\mu(d)/d)^2\le T_0.
\end{aligned}
$$

The first equality uses $\sum_{d\mid g}\varphi(d)=g$. The second uses Möbius cancellation on the divisors of $j/d$, so only $j=d$ survives.

The error is at most $(\sum_{a\le z}|a w(a)|)^2$. Each term is at most $z/a$. The harmonic sum is at most $4R+1$, and $(4R+1)^2\le z$. Thus the error is at most $z^3$. If an interval contains N primes greater than $z^3$, then

$$ N T_0^2\le\sum F(x)^2\le t T_0 + z^3,\qquad R N\le t+z^3. $$

[SquareAverage](SquareAverage.lean) proves this for integer intervals open on the left and closed on the right. [LogPanel](LogPanel.lean) handles the endpoint adjustment for the intervals used by the prime proof. The arithmetic of the sieve is exact over the rationals.

## 5. Long periods and a narrow strip of products

Among the primes above Q, put aside those with period $d\le D$. Their product divides $\prod_{i=1}^D(2^i-1)$, at most $2^{D(D+1)/2}$.

For fixed j and d the remainders r agree modulo $jd$, since $p\equiv1\bmod d$. They lie in $[0,k)$ and determine the prime. A bound from the previous chapter for the number of remaining primes is therefore

$$
B=\sum_{j=1}^{J}\tau(M-j)
   \left(1+\left\lfloor\frac{k}{(D+1)j}\right\rfloor\right),
$$

where $\tau$ counts positive divisors. We now need a better estimate for the part with the 1. Each divisor pairs with its complement. Count just the factors $x\le y$ in the band $M-J\le xy<M$, then double.

For $x\le k/128$ the number of possible j is at most $1+\lfloor J/x\rfloor$. The sum over those x is at most $LJ+\lfloor k/128\rfloor$.

For $x>k/128$ both factors exceed J. Each x can appear once at most. Its partner must be $y=\lfloor(M-1)/x\rfloor$. As x increases, y strictly decreases. This is where the interactive factor-pair experiment begins.

If the next point is $(x+u,y-v)$ with positive u and v, the product change is

$$ g=uy-v(x+u). $$

For a fixed step u and drop v this strictly decreases with x. Consequently **(u,v,g) determines the starting point**. Three different starting points in the reader take the same step (1,4). Their changes +8, 0 and −8 distinguish them.

Set $U=128A$ and $V=U\cdot16384 A^2$. If there is a later point within U steps horizontally then $v\le V$. Indeed $y\le16384 A^2 x$ by $M\le(Ak)^2$ and $k<128x$, and $vx\le u y+J$. The product change has fewer than $2J$ possible values for positive J. Charging $2J$ permits an empty interval as well. Thus at most $2UVJ$ points have a close successor. The other points are spaced by more than U, so at most $\lfloor H/U\rfloor+1$ remain.

Combining the two regions gives

$$
\sum_{j=1}^J\tau(M-j)
\le 2\left(LJ+\lfloor k/128\rfloor+
   \lfloor H/U\rfloor+1+2UVJ\right)
\le 10k/128.
$$

The last step uses $L\ge2UV$, $128LJ\le k$, $H\le Ak$ and $k\ge128$. [DivisorMotion](DivisorMotion.lean), [Packing](Packing.lean), [ShortDivisors](ShortDivisors.lean) and [ThinInterval](ThinInterval.lean) carry out this count.

## 6. The two incompatible prices for C

For the weighted part of B, choose T bounding $\tau(m)$ for every $m\le n$ with $T^5\le29^5n$. Use $D=4L^2T$. The earlier long-row estimate, valid for $L\ge512$, gives $D^2\le H$. The harmonic bound now gives

$$
L\sum_{j=1}^J\tau(M-j)\left\lfloor\frac{k}{(D+1)j}\right\rfloor
\le L^2T\left\lfloor\frac{k}{D+1}\right\rfloor\le k/4.
$$

In particular $512LB\le41Lk$.

Primes at most P have product at most $4^P$. Repeated prime factors of C need care. Each full prime power in C is at most n. For a prime above $k/128$ we have $p^3>n$ because $k\ge128^3 A^2$ and $n\le(Ak)^2$. Its multiplicity is at most two. Charge $n^{\lfloor k/128\rfloor}$ for the small prime powers and the square of the whole product of distinct primes. With N the number of middle primes we obtain

$$ C\le 2^a,\quad
a=L\lfloor k/128\rfloor+2\left(2P+D(D+1)/2+L(N+B)\right).
$$

Use $64P\le Lk$, $128H\le Lk$, $10N\le k$ and the estimate on B to get $512a\le229Lk$. See [FactorSplit](FactorSplit.lean) and [LatePrice](LatePrice.lean).

The earlier bound $k^2<256n$ gives $k<16H$. The earlier quarter-scale comparison (QuarterCut.lean in the kit) then gives

$$2^{\lfloor29L/64\rfloor+3}k\le n.$$

The elementary lower bound $C\ge\lfloor n/k\rfloor^k$ forces $a\ge(\lfloor29L/64\rfloor+3)k$. Even $29/64=232/512$ already exceeds the available $229/512$. Contradiction. [Escape](Escape.lean) gives the exact budget hypotheses.

## 7. Pay every setup cost

With $A=2^s$, $h=14+2s$ and $R=10(h+2)$ the weighted sieve uses $q=2^{1920+240s}$. The condition $L\ge2^{1928+242s}$ ensures $128(q+1)A^2\le L$ and $2UV\le L$. If k reaches this threshold too, we have $q\le k$ and $128^3A^2\le k$, so the contradiction applies. If k is smaller than the threshold, $k\le L$ and $A^2\le L$. Then $(Ak)^2\le L^3\le n$. The latter inequality holds for $L\ge16$.

For $L\ge2^{1928}$ choose the largest s with $2^{1928+242s}\le L$. This gives $L<2^{2170+242s}$ and $4^s k^2\le n$. Raising the latter inequality to power 121 gives

$$k^{242}L < 2^{2170}n^{121}\le(2^{18}n)^{121}.$$

For $512\le L<2^{1928}$ use $k^2<256n$, giving the exponent 24. For $L<512$ use $k^2<2^{46}n$, giving the uniform exponent 47. [Rate](Rate.lean) verifies these steps with natural numbers.

The constant is conservative. The proof does not imply that there is another hit, or that there is a known final row to search at every fixed even allowance.
