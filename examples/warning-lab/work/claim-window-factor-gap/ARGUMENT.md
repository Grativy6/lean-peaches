# Where the second hit can hide

[Reader](index.html) · [Summary](README.md) · [Lean sources](MAP.md)

## 1. A row pays for its own rejection

Write $S_k(n)=\sum_{i=0}^k\binom ni$ and $C=\binom nk$. The original width theorem says that reserving one shared warning adds a bit exactly when $n>k$ and $S_k(n)=2^b$ for some natural exponent $b$. The earlier proof about the middle of Pascal’s row gives $n=2k+1$ or $n>3(k+1)$ at any hit with $k>0$.

Here is the idea for later rows. If the count is a power of two, **the prime factors of C have to pass tests imposed by the whole sum**. We bound how large C can be if they all pass. We also know how large C must be just from n and k.

First assume $k\ge16$ and $n>3k$. For a true exponent,

$$
2^n S_k(n) \le 2^k\sum_{i=0}^n 2^{n-i}\binom ni=2^k3^n.
$$

Indeed each term on the left has $i\le k$. Raise both sides to the fifth power and use $3^5\le2^8$. This gives $5b\le 3n+5k$ and therefore $b+\lfloor n/k\rfloor<n$.

Let p be a prime greater than k dividing C. Write $n=pj+r$, with $0\le r<p$. Lucas’s identity gives $\binom ni\equiv\binom ri\bmod p$ for $0\le i\le k$. We have $r<k$, since otherwise divisibility of $\binom rk$ would force $p\mid r!$ with $r<p$. Thus

$$
2^b\equiv S_k(n)\equiv 2^r\pmod p.
$$

Let d be the least positive exponent with $2^d\equiv1\bmod p$. It divides $p-1$. Add $j(p-1)$ to r to get $n-j$. Cancelling $2^b$ shows that

$$
d\mid n-b-j,\qquad d\mid p-1.
$$

The first number is strictly positive by the exponent bound. From here until the final translation we need only the room for b and agreement of the prime readings. This is the content of the Lean structure **Later**. [LargeFactor](LargeFactor.lean) · [ForcedCycle](ForcedCycle.lean).

## 2. Count the prime factors that could agree

Take $H=\lfloor\sqrt n\rfloor+1$, $L=\lfloor\log_2 n\rfloor+1$. Choose any $Q\ge k$ and any threshold D. Let $J=\lfloor n/Q\rfloor$ and $M=n-b$. Charge the factors of C as follows.

1. **Repeated factors.** For every prime p the full power of p in C is at most n by the carry bound. A prime with $p^2>n$ occurs at most once. Allow $n^H$ for the small prime powers and still count all distinct primes. This deliberate overestimate keeps the proof simple.
2. **Primes at most Q.** Their product is at most the primorial through Q, which Mathlib bounds by $4^Q$.
3. **Primes above Q with $d\le D$.** Every such prime divides one of the integers $2^d-1$. Their product divides the product of those integers for $1\le d\le D$, so its binary logarithm is at most $D(D+1)/2$.
4. **Longer cycles.** Fix j and d. The possible remainders r lie between 0 and $k-1$ and agree modulo $jd$, since $r=n-jp$ and $p\equiv1\bmod d$. The remainder determines p at fixed j. Thus there are at most $1+\lfloor k/((D+1)j)\rfloor$ such primes. There are at most $\tau(M-j)$ choices of d, where $\tau$ counts positive divisors.

Consequently

$$
C\le 2^{2Q+D(D+1)/2+L(H+B)},\qquad
B=\sum_{j=1}^J\tau(M-j)\left(1+\left\lfloor\frac{k}{(D+1)j}\right\rfloor\right).
$$

This is a usable inequality before any uniform estimates. [Lanes](Lanes.lean) · [Counts](Counts.lean) · [PrimeCost](PrimeCost.lean).

## 3. Two ways of counting divisors

First sum the unweighted divisor counts over the interval. Divisors pair across the square root, so twice the number at most H suffices. For any $x\le H$, at most $1+\lfloor J/x\rfloor$ indices j satisfy $x\mid M-j$. For $A<2^w$ we use

$$\sum_{j=1}^A\lfloor X/j\rfloor\le w X.$$

Partition the indices into blocks starting at powers of two. Each complete block costs at most X. Therefore $\sum_{j=1}^J\tau(M-j)\le2(LJ+H)$.

For the remaining weighted sum, take $T=\max_{m\le n}\tau(m)$, treating $\tau(0)=0$ in Lean. We get

$$ B\le2(LJ+H)+T w\lfloor k/(D+1)\rfloor,\qquad J<2^w.$$

To control T, write the divisor count as a product of $e+1$ over prime powers $p^e$. For each prime maximize $(e+1)^5/p^e$. Beyond exponent 6 the ratio decreases because $(e+2)^5\le2(e+1)^5$. For $p\ge32$ use $e+1\le2^e$. The only factors needed in the global upper bound are the following.

| p | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximizing e | 6 | 4 | 2 | 2 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

Multiplication gives $T^5\le29^5 n$. The integer with exactly the powers in the table defeats the same estimate with 28. [Spacing](Spacing.lean) · [IntervalPairs](IntervalPairs.lean) · [DivisorCount](DivisorCount.lean) · [TwoTwentyNines](TwoTwentyNines.lean).

## 4. The bound that works at every size

For $k\ge20$ take $Q=k+LH$, $D=5LT-1$, and $w=1+\lfloor\log_2\lfloor n/k\rfloor\rfloor$. We have $LJ\le H$ since $n\le H^2$. The preceding calculation gives an integer a with $C\le2^a$ and

$$ 5a\le10k+5D(D+1)/2+35LH+wk. $$

In the other direction $\binom{3k}k\ge6^k$ from k = 20 onward, by the exact consecutive coefficient ratio. Since $2^{18}\le6^7$, we have $18k\le7a$. If $w\ge3$, we have the stronger $wk\le a$. For this step put $t=2^{w-1}$. Since $n\ge tk$ and $t\ge4$, increasing the row from $3k$ to n multiplies the coefficient by at least $(t/3)^k$. This follows by comparing the k falling factors after clearing 3. The new value is at least $(2t)^k$.

Use the first lower bound when $w\le2$ and the second when $w\ge3$. The two cases give

$$ k\le3(5LT)^2+42LH.$$

The integer estimate $2L^{20}\le11^{20}2^L$ gives $(5LT)^4\le1595^4 n$, since $2^L\le2n$. The constant 1595 is $5\cdot11\cdot29$. The ratio $L^{20}/2^L$ has its unique maximum at 29. The Lean proof checks this by a finite initial comparison and a decreasing ratio thereafter.

Suppose $L\le511$ and $k^2\ge2^{46}n$. Then $2^{22}H\le k$ since $H^2\le4n$. The first term $3(5LT)^2$ is at most $91k/100$ by squaring. The second term $42LH$ is at most $42\cdot511\, k/2^{22}$. These two contributions cannot reach k. At the smaller positive allowances $k<20$, the required inequality $k^2<2^{46}n$ follows immediately from $3k<n$. The long case follows next. [Needed](Needed.lean) · [StretchBinom](StretchBinom.lean) · [ShortBudget](ShortBudget.lean).

## 5. Long rows

For $L\ge512$ take $D=4L^2T$ and $w=L$. The inequality $2\cdot116^{20} L^{40}\le2^L$ holds at 512 and persists by the consecutive ratio. With the divisor bound it gives $D^2\le H$.

Suppose $k^2\ge256 n$. Then $16\lfloor\sqrt n\rfloor\le k$ and $512H\le33k$. Also $8D^2\le k$. With the same Q, combining the estimates gives

$$8a\le19k+56LH,\qquad 5k\le2a,\qquad k\le56LH.$$

The middle comparison here uses $\binom{3k}k^2\ge2^{5k}$, starting at 16. Put $i=\lfloor L/32\rfloor$ and $t=\lfloor29L/64\rfloor+3$. We have $224L\le2^{i+2}$ and $2(t+i+2)+1\le L$. Thus $224L\,2^t\le H$. From $k\le56LH$ and $H^2\le4n$ it follows that $2^t k\le n$. The elementary lower bound $\binom nk\ge(2^t)^k$ now gives $tk\le a$. But $512t\ge231L+1217$, which contradicts the upper bound on $8a$ using $512H\le33k$.

Thus $k^2<256n$ when $n\ge2^{511}$. For $k\ge2^{279}$, the uniform result $k^2<2^{46}n$ already forces n into the long range. This gives the simple width-only version of the stronger bound. [GapMeter](GapMeter.lean) · [QuarterCut](QuarterCut.lean) · [LongRows](LongRows.lean) · [QuadraticGap](QuadraticGap.lean).

## 6. An independent distinction at sixteen swaps

The same modular reading has a smaller use. The orders of two modulo 17 and 19 are 8 and 18. For k = 16, the first clock demands $b\bmod8=(n\bmod17)\bmod8$. On the second clock take $r=n\bmod19$. Its demanded exponent modulo 18 is r for $r\le16$, 8 for $r=17$ and 0 for $r=18$.

Call the two requested residues x and y. A common exponent exists exactly when they have the same parity. In that case $9x+64y$ works. This is a compatibility test and can accept a non-hit. For instance, both clocks accept row 36. The linear exclusion already settles that row.

The conflict pattern has 160 ones among 323 positions. Any step coprime to 323 permutes these positions. In particular this holds for every power of two. The pattern also has least period 323. If d were any other period, sum over a rectangle of d starts and 323 offsets. Summing in the two orders shows $323\mid160d$, hence $323\mid d$.

At positive width w, the count sequence modulo $2^w$ has period $2^{w+4}$. Starting rows $33+j2^{w+4}$ all give exactly the same binary sequence, yet the prime clocks reject 160 out of every 323. This supplies arbitrarily late losers sharing the winning trace with 33. Even the complete binary sequence at one fixed width cannot decide the hit.

To keep the entire future of the clock rejection pattern as well, it suffices to save the starting row modulo 323. The 323 starts $j2^{w+4}$ for $0\le j<323$ have one binary trace but different clock futures, by the least-period argument. Thus 323 private states, or nine fixed-width bits, are both sufficient and necessary. [TwinDials](TwinDials.lean) · [WithinEnding](WithinEnding.lean) · [DistantView](DistantView.lean) · [ExtraMemory](ExtraMemory.lean).
