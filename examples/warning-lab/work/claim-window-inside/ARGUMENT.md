# Two neighboring divisors and a single ending

[Overview](README.md) · [Experiment](index.html) · [Lean map](MAP.md)

## 1. Pairing the partial sum

Write $S_k(n)=\sum_{i=0}^k\binom ni$, $N=n+1$ and $\delta_k=1$ for even k, 0 for odd k. Let $I_k$ consist of the positive integers at most k of the same parity as k. Pair successive terms starting at the high end. Pascal’s identity gives

$$ F_k(N):=S_k(N-1)-\delta_k=\sum_{j\in I_k}\binom Nj. $$

This handles the constant term explicitly. For instance at k = 2 the right side is $\binom N2$. Throughout the arithmetic argument $N\ge1$. Put $D_k=\operatorname{lcm}(I_k)$, with empty LCM equal to 1, and $L_k=\operatorname{lcm}(1,\ldots,k)$.

Since $j\binom Nj=N\binom{N-1}{j-1}$, we have $N\mid D_k F_k(N)$. For $k=2m>0$ the multiplier is $2L_m$. For $k=2m+1$ it is the LCM of the positive odd numbers up to k. At a hit with $S_k(n)=2^b$ this gives the upper neighbor. Applying the same argument directly to every positive index in the original sum gives the lower neighbor. In particular for even k,

$$ n\mid L_k(2^b-1),\qquad n+1\mid D_k(2^b-1). $$

At 16 these constants are **720,720** and **1,680**. [BothParities](BothParities.lean) · [TwoAnchors](TwoAnchors.lean).

## 2. What reduction modulo a prime sees

Suppose $N=P h$ with $P=p^a$ a power of a prime. Any index j for which $P\nmid j$ contributes zero modulo p. Indeed, if p did not divide the coefficient then $P\mid j\binom Nj$ would force $P\mid j$. At a remaining index $j=Pi$, Lucas gives $\binom{Ph}{Pi}\equiv\binom hi\bmod p$. Therefore

$$ S_k(n)\equiv\delta_k+
\sum_{\substack{1\le i\le k/P\\ Pi\equiv k\pmod2}}\binom hi\pmod p. $$

The parity of **Pi** matters when p is 2. When p is odd and k is odd, the band $P\le k<3P$ leaves only index $i=1$. When p is odd and k is even, $k<2P$ leaves only the constant 1. In the latter case a hit requires the multiplicative order of 2 modulo p to divide b.

A second consequence of Lucas will be useful. For $k<p^r$ all the binomial coefficients up to index k modulo p depend only on the top argument modulo $p^r$. In particular when $p>k$, the count $S_k(n)\bmod p$ is determined by $n\bmod p$. [InsidePrime](InsidePrime.lean) · [TopThird](TopThird.lean).

## 3. Every possible multiplier, even far down the list

Call the least positive c for which $N\mid cF_k(N)$ the price of row $N-1$. It is

$$ d(N)=N/\gcd(N,F_k(N)). $$

This follows by dividing through by the gcd and canceling the coprime remainder. Thus the successful multipliers are exactly the multiples of $d(N)$, and $d(N)\mid D_k$.

For the converse fix a divisor d of $D_k$. For each prime p dividing $D_k$ let $e=v_p(d)$ and $r=1+\lfloor\log_p k\rfloor$. Prescribe one residue for N modulo $p^r$.

* For e = 0 choose 1.
* For e positive let y be the **smallest index** of $I_k$ divisible by $p^e$. Choose y.

Why does this work? The LCM guarantees such an index, so $p^e\le k$ and $e<r$. If $p^{e+1}$ divided y then $y/p$ would be a smaller admissible index. For odd p the parity persists. For p = 2 the quotient is still even because $e\ge1$.

At the reference value y the terms below index y vanish modulo p by Section 2. The ones above y vanish as integers, leaving $\binom yy=1$. Thus in the e positive case every N in the chosen class has $v_p(N)=e$ and $F_k(N)\equiv1\bmod p$.

The Chinese remainder theorem combines these prescriptions in one class modulo

$$ U_k=\prod_{p\mid D_k}p^{1+\lfloor\log_p k\rfloor}. $$

Take the empty product as 1. For every positive N in that class, $\gcd(D_k,N)=d$ and $\gcd(d,F_k(N))=1$. The first fact makes d sufficient by taking the gcd of $D_k F_k(N)$ and $N F_k(N)$. The second makes d necessary since $d\mid N$. Every interval of $U_k$ consecutive rows meets this class.

This proves exact range and recurrence. It makes no claim that $U_k$ is the shortest possible window. At 16 the product is $32\cdot27\cdot25\cdot49=1\,058\,400$. Every one of the 40 divisors occurs in each such interval. The full price 1,680 requires $1680\mid N$. The first candidate has $N=1680$ and costs only 336. The next has $N=3360$ and really needs 1,680. [PrimeSeat](PrimeSeat.lean) · [ChosenDigits](ChosenDigits.lean) · [EveryPrice](EveryPrice.lean) · [PriceWitness](PriceWitness.lean).

Even allowing a fixed right side t gives a sharp rule. For nonnegative integers c and t, $cS_k(n)\equiv t\bmod(n+1)$ throughout any infinite tail if and only if $D_k\mid c$ and $t=c\delta_k$. Multiply the claimed congruence by $D_k$. The difference between the two fixed integers $D_k t$ and $D_k c\delta_k$ must vanish modulo arbitrarily large integers, so the two agree. Then use a full-price witness beyond the chosen starting point.

## 4. Two observers can require incompatible exponents

Suppose k is odd and $P=p^a,\ Q=q^u$ are powers of distinct odd primes with $P\le k<3P$ and $Q\le k<3Q$. At $n+1=PQt$, Section 2 gives $S_k(n)\equiv Qt\bmod p$ and $S_k(n)\equiv Pt\bmod q$. Thus

$$ S_k(n)\equiv(P+Q)t\pmod{pq}. $$

Take $P=9,Q=11$. These work for all eight odd allowances from 11 through 25. Since $5\cdot20\equiv1\bmod33$ and $2^{10}\equiv1\bmod33$, the exact test for a proposed exponent b is

$$ S_k(99t-1)\equiv2^b\pmod{33}\quad\Longleftrightarrow\quad
t\equiv 5\cdot2^{b\bmod10}\pmod{33}. $$

The ten possible residues, in exponent order, are 5, 10, 20, 7, 14, 28, 23, 13, 26 and 19. Thus this test rules out 23 of 33 multiplier classes throughout the family.

For $t=1$ the count is 2 modulo 3 and 9 modulo 11. The former demands b odd and the latter demands b equal to 6 modulo 10. Row 98 at 17 swaps even passes the earlier condition $99\mid L_{17}/2$. For $t=5$ the two clocks agree with b = 10, but the actual count at 17 swaps still has multiple ones in binary. [NinetyNine](NinetyNine.lean) · [Clock reader](index.html#clocks).

## 5. Two neighboring factors at 16 swaps

Assume $n>16$ and $S_{16}(n)=2^b$. At row 33 we know b = 32. For any other hit the earlier million-bit theorem gives $n\ge2^{1048572}$. The growth bound in the prior inputs gives $n^{16}\le 2^{2152} S_{16}(n)$, where 2,152 is a convenient upper bound on its overhead. Consequently

$$ b\ge16\cdot1\,048\,572-2\,152=16\,775\,000. $$

First suppose **b is prime**, and write $B=b$. The same reduction through the short list works if $b=B^a$ for a positive a and a prime base $B\ge16\,775\,000$. The lower bound on b alone does not imply this size restriction on B.

Write $M=2^b-1$. Every prime divisor r of M has the order of 2 modulo r dividing b. The order cannot be 1, so it is divisible by B. It also divides $r-1$. Every divisor of M therefore leaves remainder 1 modulo B. Repeated application of Fermat’s little theorem gives $2^b\equiv2\bmod B$.

Section 1 lets us write

$$ n=c x,\qquad n+1=d y,\qquad c\mid720720,\quad d\mid1680,\quad x,y\mid M. $$

It follows that $n\equiv c$ and $n+1\equiv d$ modulo B. The small factors are positive and $c+1,d<B$, so **d = c + 1**. Also $B>16$, hence $S_{16}(c)\equiv S_{16}(n)\equiv 2\bmod B$.

The possible values of c from the two divisor conditions are

$$ 1,2,3,4,5,6,7,9,11,13,14,15,20,39,55,104. $$

At $c=1$ the count is 2. For $2\le c\le20$ it is strictly above 2 and at most 1,047,225. At $c=104$ the difference $S_{16}(c)-2$ is $587512\cdot793343\cdot6918389$. Every possible prime divisor is too small.

| c | Difference from 2 | Only remaining candidate for B |
| ---: | ---: | ---: |
| 39 | 76 × 1,218,083,957 | 1,218,083,957 |
| 55 | 2,865 × 16,771,074,169 | 16,771,074,169 |

For each last factor in the table, its quotient by any possible B would be below 1,000. Lean checks no integer from 2 through 999 divides it. This proves the necessary equality without any assumption about the primality of those numbers. [OneResidue](OneResidue.lean) · [Consecutive](Consecutive.lean) · [FewLeft](FewLeft.lean).

The reduction also applies to any positive even k under the corresponding explicit size hypotheses. For a prime power exponent with base larger than $L_k+1$, $D_k$, k and $S_k(D_k)$, only $c=1,d=2$ can survive. This is the general statement in `short_or_one`.

## 6. The two tables and the one place

For a prime exponent itself the remaining two numbers would be b. The table for $S_{16}(n)$ modulo 19 repeats every 19 rows by Section 2. The one modulo 29 repeats every 29 rows. Reduce the exponent modulo 18 or 28 respectively.

| Proposed b | Modulus | Exponent remainder | Required count remainder | Rows producing it in a complete period |
| ---: | ---: | ---: | ---: | ---: |
| 1,218,083,957 | 19 | 17 | 10 | 0 |
| 16,771,074,169 | 29 | 17 | 21 | 0 |

This checks all n. Only $(c,d)=(1,2)$ remains, giving $n\mid M$ and $(n+1)/2\mid M$. They are coprime, so their product divides M. Moreover $n\equiv1\bmod b$.

For any odd b and any prime r dividing M, $2^{(b+1)/2}$ squares to 2 modulo r. The quadratic residue criterion for 2 gives $r\equiv1$ or $7\bmod8$. This is also true of every product of these primes. Thus $n\equiv1$ or $7\bmod8$, and $(n+1)/2\equiv1$ or $7\bmod8$. The second condition leaves $n\equiv1$ or $13\bmod16$. The first rules out 13.

Now use the earlier low-four-bit theorem in the same replay. Two later hits at sixteen swaps with the same ending must coincide. **Across all run counts and all prime exponents, at most one row remains.** Its ending matches 33. The earlier separation theorem on that ending also gives $2^{36}\mid n-33$ and $2^{37}\nmid n-33$.

For a larger power of a prime base B, the two tables test b itself and cannot automatically discard powers of the displayed bases. In either extra case, $d=40$ or $56$. Both are 8 modulo 16 and y is odd, so $n=dy-1$ is 7 modulo 16. Thus there are at most **two** later rows in the whole family with prime base at least 16,775,000. [TwoTables](TwoTables.lean) · [JustOne](JustOne.lean) · [TwoSlots](TwoSlots.lean).

## Unresolved

It remains open whether any of these later rows exist. The large-base result gives no restriction of its own on powers of smaller primes or on exponents with multiple distinct prime factors. The earlier sixteen-ending ceiling still applies to the complete set of later hits.
