# From two final differences to a double logarithm

[Experiment](index.html) · [Introduction](README.md) · [Lean map](MAP.md)

## 1. The contract

For $n$ labeled runs and at most $k$ changes, exactly

$$S_k(n)=\sum_{j=0}^k\binom nj$$

legal subsets must be identifiable. Every violation shares one warning. With fixed-width messages, the warning costs another bit exactly when $n>k$ and $S_k(n)$ is a power of two. We keep the earlier definition Window.Warning.Extra for a hit.

The original halfway answer is $n=2k+1$. Exactly one of each pair of complementary subsets is legal, so $S_k(2k+1)=2^{2k}$. No earlier hit is possible. Every hit has a count divisible by $2^{2k}$.

There are two routes through this study. Sections 2–5 need no certificate of stable readings. Sections 6–9 use such a certificate to construct specific candidates and a sharper bound.

## 2. Use every row sharing one ending

For $k>0$ a fixed reading modulo $2^b$ is a union of at most $k$ disjoint binary endings, by the earlier 2-adic interpolation theorem. An ending of length $d$ is one remainder $r$ modulo $q=2^d$, and describes every index congruent to it. Take a zero ending at positive precision $b$. Then $2^b$ divides $S_k(r+qt)$ for **every** natural $t$. All forward differences on that progression are also divisible by $2^b$.

Let $\Delta_q F(n)=F(n+q)-F(n)$. The final two differences satisfy

$$\Delta_q^k S_k(r)=q^k,$$

$$2\Delta_q^{k-1} S_k(r)=q^{k-1}\bigl(2(r+1)+(k-1)(q-1)\bigr).$$

[Differences](Differences.lean) proves them from Pascal addition. A unit step lowers the allowance by one. A step of size $q$ is a sum of $q$ such unit steps. Repeat until the remaining function is $S_1(n)=n+1$. The sum of the step offsets is $q(q-1)/2$, explaining the factor of two. One further difference gives the first identity.

Consequently $b\le dk$ and the second displayed expression is divisible by $2^{b+1}$. The first inequality already forces $d>0$.

## 3. Even and odd allowances

When $k$ is even the bracket is odd. Thus

$$b+1\le d(k-1).$$

For odd $k\ge3$, write $k=2h+3$. Divide the second difference expression by two. The bracket becomes $(r-h)+(h+1)q$. The term involving $q^k$ already vanishes modulo $2^b$, leaving

$$2^b\mid 2^{d(k-1)}(r-h).$$

Put $m=\lfloor\log_2 k\rfloor$. If $b>d(k-1)+m+h$, the representative $r$ agrees with $h$ modulo $2^{m+h+1}$. The earlier period theorem forces $S_k(r)$ and $S_k(h)$ to agree modulo $2^{h+1}$. But $S_k(h)=2^h$ since all subsets are legal at $h$ runs. It cannot agree with zero at that precision.

Define $P=0$ for even $k$ and $P=m+(k-3)/2$ otherwise. [LastDigits](LastDigits.lean) proves the common inequality

$$b\le d(k-1)+P,\qquad k\ge2.$$

This argument uses the promise that the ending works throughout the progression. A single sample at $r$ would not justify taking either difference.

## 4. A short interval with at most k hits

At a hit $n\ge2k+1$. The last summand alone gives

$$n^k\le(2k)^k S_k(n)\le 2^C S_k(n),\qquad C=k(m+2),$$

since the falling product for $\binom nk$ has $k$ factors at least $n/2$, and $k!\le k^k$.

Take positive $w$ and an exponent $t$ satisfying

$$C+P+(k-1)w\le t.$$

Every hit in $[2^t,2^{t+w})$ has count a power of two at least $2^{tk-C}$. Hence it gives a zero reading of length $b=tk-C$. Every ending for that reading must have

$$d(k-1)\ge tk-C-P\ge(t+w)(k-1).$$

So $d\ge t+w$. Two rows in the interval cannot share that many low digits. At most $k$ endings were available. Thus there are at most $k$ hits in the entire interval, by [ShortBands](ShortBands.lean).

## 5. Count the intervals, including the exceptions

Write $H_j=C+P+(k-1)2^j$. The exponent range from $H_j$ to $H_{j+1}$ divides into $k-1$ intervals of width $2^j$ obeying the previous condition. Together they add at most $k(k-1)$ to our ceiling.

Below $2^{H_0}$ we use $S_k(n)\le(n+1)^k$, proved by adding one binomial column at a time. The positive exponents of pure powers there are at most $kH_0$. Distinct hit rows have distinct exponents because the count increases strictly. Applying the interval argument repeatedly gives

$$\#\{n<2^{H_j}:\operatorname{Extra}(n,k)\}\le kH_0+k(k-1)j.$$

Let $\ell$ be the floor binary logarithm, with $\ell(0)=0$ as in Lean. [DoubleLog](DoubleLog.lean) proves for every $N$ and $k\ge2$

$$\boxed{\#\{n\le N:\operatorname{Extra}(n,k)\}\le kH_0+k(k-1)(\ell(\ell(N))+1).}$$

For $k=0$ every positive row is a hit. For $k=1$ the hits are precisely $2^e-1$ for $e\ge2$. In either case, below or at $N=2^{2^j}$ there are at least $2^j-1$ hits. This eventually exceeds any $A+Bj$. [Threshold](Threshold.lean) proves both directions of the threshold $k\ge2$. The double logarithm is an upper bound. No claim of sharp asymptotic growth or infinitely many hits is made for $k\ge2$.

## 6. From a restart price to a short list

Suppose the earlier tree successfully counted $c$ positions per period for zero at precision $B$, including all finer extensions. Retain every contributing leaf of its calculation. Each has a base row $r$, an extra input depth $a$ and slope valuation $v$. With $q=2^{m+a}$ we have

- $0\le r<q$ and $a\le v\le\min(2a,B)$.
- $2^v$ divides $S_k(r)$.
- $S_k(r+q)-S_k(r)$ contains exactly $v$ twos.

[Extract](Extract.lean) and [Collection](Collection.lean) prove that every row giving zero at $B$ bits falls into at least one retained branch. The prices sum to $\sum 2^{v-a}=c$.

For any $b>B$ and reading $y$ divisible by $2^B$, a retained branch contributes exactly one ending of length $m+a+b-v$. Indeed the previous stable-slope theorem identifies the low $b-v$ bits of the step number. Removing the highest of those digits permits the step number differing by $2^{b-v-1}$, which fails the reading. This makes the ending indispensable.

[Ending](Ending.lean) and [Atlas](Atlas.lean) prove that the list equals the earlier minimal cover. Each ending contributes $2^{v-a}$ positions per period. A duplicate would strictly reduce the sum after deduplication, contradicting the already proved price $c$. The retained list therefore has no duplicate endings. Its length is at most $k$.

## 7. Which rows must we actually test?

Set $L_j=2^{j+1}-2$. Start with $R_0=r$ on one branch. At each step choose the unique new digits giving another $2^{j+1}$ zeroes in the count, using the two-reading congruence and an inverse of the odd part of the slope. [Seed](Seed.lean) proves the invariant with $Q_j=2^{m+a+L_j}$. For any row $n$ on the branch,

$$2^{v+L_j}\mid S_k(n)\quad\Longleftrightarrow\quad n\bmod Q_j=R_j,\qquad 0\le R_j<Q_j.$$

The update is justified because $v+L_j+2^{j+1}\le 2(a+L_j)+2$. Thus the linear forecast has enough precision at every stage. The next stride satisfies $Q_{j+1}Q_0=4Q_j^2$.

For $k\ge2$ and $Q_j\le n<Q_{j+1}$,

$$2S_k(n)\ge2S_2(n)>n^2\ge2^{2(m+a+L_j)}.$$

At a hit the count is a power of two. Its exponent is at least $2(m+a+L_j)\ge v+L_{j+1}$. The invariant now forces **$n=R_{j+1}$**. Below $Q_0$ the only member of the branch is $r$. [BandsLive](BandsLive.lean) proves this coverage, including the case when a row reappears across stages.

## 8. A stronger bound when the tree succeeds

Through stage $J$, there are at most $k(J+1)$ candidate slots. They cover all hits below $2^{m+L_J}$ whose counts are divisible by $2^B$. If $B\le2k$, every hit qualifies. Otherwise smaller exponents contribute at most $B$ additional hits. [ShortList](ShortList.lean) and [Counting](Counting.lean) prove the bounds and the exact filter on candidate rows.

Consequently the coefficient of $\ell(\ell(N))$ can be reduced to $k$ when the zero-reading price settles. [Families](Families.lean) proves this for certified allowances, primes and allowances one or three steps past an odd prime. The general result in Section 5 also covers allowances for which we have no such certificate.

## 9. A worked million-bit case

At eighteen swaps the depth-12 tree returns 168 futures from 18 branches. The [list](Orchard18.lean) is computed in Lean. Their initial depths $a$ have multiplicities 8, 4, 2, 2 and 2 at depths 0, 1, 2, 3 and 6 respectively. Here $v=2a$ in each case, so the future count is

$$8+4\cdot2+2\cdot4+2\cdot8+2\cdot64=168.$$

Since $12\le36$, every hit qualifies. At $J=19$, $4+L_J=1,048,578$. All possible hits below $2^{1048578}$ are covered by the 360 slots.

| Slots | Interpretation |
| ---: | --- |
| 45 | Row at most 18. Overflow impossible. |
| 4 | The known hit at 37 is still the representative. |
| 310 | The count fails the first residue test. |
| 1 | The count passes the first test but fails the second. |

The first filter reduces modulo $2^{17}-1=131071$. A power of two must still look like a power of two. Among the unaccounted slots the sole survivor lies on the branch starting at 14, stage 3. Its row is $393230=14+3\cdot2^{17}$. The row reduces to 17, which is below the allowance. The reduced count is therefore $2^{17}\bmod131071=1$.

Use $2^7-1=127$ instead. The row reduces to 38 and the count to **18**. That remainder cannot be a power of two modulo 127. Both moduli are coprime to each index through eighteen, which justifies evaluating the count at the reduced row. The precise level-17 pass, level-7 failure and complete finite interval are proved in [Sieve18](Sieve18.lean).

There is another reason to reject this row. Its count has only sixteen trailing binary zeroes. The halfway rule requires at least 36 for a hit. The two filters illustrate what limited observations can and cannot distinguish. Neither needs to be presented as the only possible way to reject the row.

The 360 slots refer to computed positions and can repeat. The display groups the slots by those four categories. The formal coverage includes every natural run count below the stated bound. The [unbounded equivalence](Orchard18.lean) leaves an infinite sequence of stages to investigate.
