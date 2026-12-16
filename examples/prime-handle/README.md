# Same handle, different primes

[When any hit will do](../where-to-read/README.md) · [Proof map and replay](MAP.md) · [Two neighboring readings](ExactMove.lean) · [The receipt](Address.lean) · [When the price stays the same](../prime-space/README.md)

**How can you know where to look before you know what you will find?**

Take a row $n$ of Pascal’s triangle, a prime $p$ with $p\le n$, and a fixed integer $g\ge0$ divisible by $p$. Keep the gap $d=n-p$. We require $d+1<p$. The chosen prime can be any prime in this range.

At column $i$ read $R_i=\gcd(g,\binom ni)$. Then

- **The address** is $d+1$. It is the first inside column where the reading contains $p$ as a factor.
- **The answer** is the part of the new reading left after canceling what the neighbors share.

$$p=\frac{R_{d+1}}{\gcd(R_d,R_{d+1})}.$$

The observer who chooses the address can work from the gap alone. The decoder of the two readings needs neither the row nor the gap. This division of information matters. A reader already given both $n$ and $d$ can simply subtract.

## Try 77

Cover the row and prime columns. In both examples the test number is 77 and the gap is five. The handle points to columns 5 and 6.

| Earlier | Later | New factor | Row | Prime |
|---:|---:|---:|---:|---:|
| 11 | 77 | $77/11=7$ | 12 | 7 |
| 7 | 77 | $77/7=11$ | 16 | 11 |

The last reading by itself leaves two answers. Now use the same 77 at gap one. Rows 8 and 12 give **1 → 7** and **1 → 11**. This time the earlier reading leaves two answers.

These are genuine binomial coefficients tested against the supplied integer 77. The prime in the first example need not be the largest prime in its row.

## The positive half of APCI

[APCI’s declared interface](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/projects/APCI/APCILeanAudit/Interface.lean) asks whether two cases with identical retained information can give different answers. [BridgeAPC](BridgeAPC.lean) identifies PEACHES’ [receipt decoder](../../CleanPeaches/Translation/Receipts.lean) with the APCI decoder on reachable pairs by definitional equality.

For the **first-column** question, a record suffices exactly when cases sharing that record have the same gap. Sufficiency follows by adding one. Necessity follows by subtracting one from the first address. This claim concerns the earliest column. A later shared hit would answer a different question.

For the **prime** question, two neighboring readings from the same case suffice. Either reading in isolation can fail even when accompanied by the gap and $g$. A single valid reading can still settle a particular case.

## What controls the change?

This step works for every $0\le d<n$, including composite $n-d$. Let $X=R_d$, $Y=R_{d+1}$ and $t=\gcd(n-d,d+1)$. Then

$$\frac{Y}{\gcd(X,Y)}=\gcd\left(\frac{g}{X},\frac{n-d}{t}\right),\qquad
\frac{X}{\gcd(X,Y)}=\gcd\left(\frac{g}{Y},\frac{d+1}{t}\right).$$

The underlying identity is $\binom n{d+1}(d+1)=\binom nd(n-d)$. Cancel the common factor of the numerator and denominator first. The new reading can gain only what the reduced numerator supplies and the part of $g$ left over can accept. [ExactMove](ExactMove.lean) proves both directions of this accounting for positive entries related by a cross product.

When $p=n-d$ is prime and $d+1<p$, the old column lacks $p$ and the new one contains it. The gain is exactly $\gcd(g,p)$, including 1 when $g$ lacks the prime. If the old reading is 1, the next reading itself is the answer. [Catch](Catch.lean) also gives a sufficient condition for this simpler case using the prime factors of the integers strictly above $p$ through $n$.

The strict inequality matters. At $n=13,p=7$ the band would start at 7 and already be over. No column contains 7. For a composite example take $n=11,d=3,g=8$. The step uses $8/4$, and the readings are 1 and 2.

## How much ambiguity fits in the last reading?

[35 is the least possible last reading with two different prime answers](ThirtyFive.lean), even without retaining the gap. The least common gap permitting a tie is 3. Both bounds are attained together. At the next level, [2,431 and gap 9](ThreeTargets.lean) are the corresponding minima for three targets.

| Test number | Gap | Rows | Earlier readings | Shared last reading | Recovered primes |
|---:|---:|---|---|---:|---|
| 35 | 3 | 8, 10 | 7, 5 | 35 | 5, 7 |
| 2,431 | 9 | 20, 22, 26 | 221, 187, 143 | 2,431 | 11, 13, 17 |

There is an exact compatibility test. Fix $d$ and a finite set of primes greater than $d+1$. They can all share a last reading **if and only if** each pair $p<q$ satisfies

$$q\le p+d,\qquad 2p\le q+d.$$

To see why, the later coefficient in row $p+d$ has numerator interval $[p,p+d]$. If it contains the larger prime $q$ as a factor, that interval has to reach $q$. In the other row the interval begins at $q$, so it must reach at least $2p$ to supply $p$. Neither prime is canceled by $(d+1)!$. Conversely these inequalities put both factors into both intervals. [Realize](Realize.lean) checks that the product of the entire set works as one common test number.

In increasing order, the distances $p-d$ at least double. The first distance is at least 2 and the last prime is at most the first plus $d$. Thus [any $m$ distinct possibilities obey](Spacing.lean) $2^m\le d+2$. This is an upper bound. Availability of primes still matters.

## Why column six came up twice

In both workshop examples, $g$ comes from an earlier panel of inside entries in the same row. Here the earlier reading at column 5 happens to be one.

| Row | Earlier columns | Prime factors of their gcd | Column 6 leaves |
|---:|---|---:|---:|
| 118 | 59, 27, 48 | 7 | 113 |
| 4566 | 2283, 2198, 84, 56 | 23 | 4561 |

[Sixth](Sixth.lean) checks the actual panel gcds and the earliest possible target column. The first case continues [Still six](../prime-space/README.md). On 4566 the minimum list sizes at budgets zero through six are **1, 2, 3, 6, 10, 10, 11**. Eleven suffices forever.

At two columns the only shortest list is **3, 7, 761**. At three, take **2, 3, 11, 83, 761** and either **13 or 4561**. Both choices drop 7. At four, 7 is compulsory again. There are exactly 23 shortest lists, each with the same nine fixed labels. Appending column 6 to the displayed panel eliminates all but the one ending in 4561. That list covers five columns.

[Schedule](Schedule.lean) proves that a growing list can meet any collection of exact prices unless the collection contains both 2 and 3. An extra place at either stage suffices. The earlier conflict and the later unchanged price occur at different stages.

## Unresolved

The gap determines a first query. How much of it must travel if any successful query is acceptable? The separate question about two simultaneous spare places in an arbitrary Pascal row also remains open.
