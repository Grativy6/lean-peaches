# Where the extra twos went

[Try the reader](index.html) · [Main statement](README.md) · [Proof map](MAP.md)

## 1. The short argument once we know the depth

Let $k=2M-1\ge3$ be odd. Write $N=n+1$, $u=v_2(N)$, $t=v_2(M)$ and $a=\lfloor\log_2 k\rfloor$. Here $v_2(x)$ counts factors of two in a nonzero integer. The legal count is

$$S_k(n)=\sum_{j=0}^k\binom nj=\sum_{j=0}^{M-1}\binom N{2j+1}.$$

The last identity pairs adjacent terms by Pascal's rule. The exact depth theorem in [Depth](Depth.lean) and [OldNumerator](OldNumerator.lean) is

$$\boxed{\quad k<2^u,\quad u\ge t+3\quad\Longrightarrow\quad v_2(S_k(n))=u+2t.\quad}$$

At a hit the warning is possible, the count is a power of two, and the earlier halfway result gives $n\ge2k+1=4M-1$. If the two depth hypotheses held, that power would be

$$2^{u+2t}\le NM^2.$$

But $S_k(n)\ge\binom N3=Nn(n-1)/6>NM^2$ for $M\ge2$ and $n\ge4M-1$. [Tighter](Tighter.lean) gives the contradiction and proves

$$u\le\max(a,t+2).$$

The odd part is easier. Let $C$ be the least common multiple of the odd indices through $k$. Every odd $j\le k$ satisfies $j\binom Nj=N\binom{N-1}{j-1}$. Hence $N\mid C S_k(n)$. At a hit the odd part of $N$ divides $C$. Together these two observations give the new divisor

$$N\mid B=C\,2^{\max(a,t+2)}.$$

## 2. The exact multiplier

The ordinary $L=\operatorname{lcm}(1,\ldots,k)$ is $C2^a$. When $M=2^t$, we have $a=t$, so $B=4L$. This is exactly the case where $k$ is written entirely in ones. Otherwise $M\ge3\cdot2^t$ gives $a\ge t+2$, so $B=L$.

Why is the 4 unavoidable? At the actual halfway hit, $N=4M$. For $M=2^t$ this is $2^{a+2}$. Any multiplier of $L$ covering that one hit must itself include at least two factors of two. [FourTimes](FourTimes.lean) proves the converse too. It uses Mathlib's ordinary Nat.lcmUpto.

The earlier bound was $C2^{a+v_2(H)}$, where $H$ is the numerator of the sum of the first $M$ odd reciprocals after clearing by their odd product. Sections 4 and 5 also prove $v_2(H)=2t$. The exact saving in the exponent is $2(t-1)$ for the all-ones case and $2t$ otherwise. [Savings](Savings.lean) proves the two formulas.

| k | Old exponent of 2 | New exponent | Ratio of divisors |
| ---: | ---: | ---: | ---: |
| 3 | 3 | 3 | 1 |
| 7 | 6 | 4 | 4 |
| 11 | 5 | 3 | 4 |
| 15 | 9 | 5 | 16 |
| 31 | 12 | 6 | 64 |
| 63 | 15 | 7 | 256 |
| 255 | 21 | 9 | 4096 |

The odd part is unchanged. This is a bound on the divisor used by the search. For example at 7 it is 1,680, although earlier work already established that the only hit is 15.

## 3. A sharp ceiling without computing an LCM

Write $L_j$ for the ordinary LCM through $j$. For $s\le r-s$ we have

$$L_r\mid \binom rs L_{r-s}.$$

Indeed any $d\le r-s$ already divides $L_{r-s}$. Otherwise take $i=r-d<s$, $j=s-i>0$. Then

$$\binom rs\,j\binom sj=\binom ri\,d\binom{d-1}{j-1}.$$

The factor $j\binom sj$ divides $L_s$ by the binomial divisibility lemma in Mathlib, hence divides $L_{r-s}$. This covers every $d$ through $r$.

Take $s=\lfloor r/2\rfloor$. The binomial factor is at most $4^s$. For even $r$ the whole row sums to $4^s$. For odd $r$ the two middle terms are equal and the row sums to $2\cdot4^s$. Thus $L_r\le4^s L_{r-s}$. Starting at $r=3,4$ and inducting gives $32 L_r\le3\cdot4^r$ for every $r\ge3$.

Since a hit has $N\le4L_k$, we obtain

$$\boxed{8(n+1)\le3\cdot4^k.}$$

The hit at $(n,k)=(23,3)$ attains equality. [LcmBand](LcmBand.lean) proves the best numerator for denominator eight. [OddFrontier](OddFrontier.lean) deduces $n<2^{2k-1}$ and proves that no uniform reduction to $2k-2$ bits works.

## 4. Why the depth formula works

All calculations here take place in the 2-adic integers. Odd denominators have inverses. We divide by other elements only when divisibility has been established. In the proof, a function $f(a)$ has controlled variation when

$$2(a-b)\mid f(a)-f(b)$$

for all natural $a,b$. [BlockRing](BlockRing.lean) calls this property Smooth. It is a divisibility condition, with no differentiability assumption. Sums and products preserve it. So does the average $[f(2a)+f(2a+1)]/2$. The numerator is even, and shifting $a$ to $b$ changes both terms by multiples of $4(a-b)$.

### Odd reciprocals in a block

For a block of $2^s$ terms starting at the even offset $L=2^{s+1}a$, put

$$H_s(a)=\sum_{j=0}^{2^s-1}\frac1{L+2j+1}.$$

We need the stronger statement $H_s(a)=2^{2s}A_s(a)$ where $A_s$ is odd and has controlled variation. It holds at $s=0$. For $s=t+1$ pair the first and last denominators, then work inward. Each pair $x_j,y_j$ has sum $2^{t+2}(2a+1)$. Thus

$$H_{t+1}(a)=2^{t+2}(2a+1)\sum_{j<2^t}1/(x_j y_j).$$

The inner terms are odd. Two terms at $i,j$ differ by a multiple of $4(i-j)$ because the products have the same sum of factors and their difference is $(x_i-x_j)(y_i-x_j)$. The first factor is $2(i-j)$ and the second is even. Splitting a sum of length $2^t$ into halves, corresponding entries differ by multiples of $2^{t+1}$. The sum is therefore exactly $2^t$ times an odd value by induction.

Changing $a$ to $b$ moves each denominator by $2^{t+2}(a-b)$. Even after taking out $2^t$, the normalized sum retains controlled variation. This proves the stronger statement in [HarmonicPair](HarmonicPair.lean) and [Harmonic](Harmonic.lean).

### What changes when the row is present?

For any $N$ divisible by $2^u$, write

$$P(N,L,r)=\prod_{i=1}^r(1-N/(L+i)),\qquad
W_s(a)=\sum_{j<2^s}\frac{P(N,2^{s+1}a,2j)}{2^{s+1}a+2j+1}.$$

Each denominator $L+i$ in the product for $W_s$ contains at most $s$ twos. In fact $2^s/(L+i)$ has controlled variation in $a$. Subtract two such fractions and cancel $2^s$ against the offset difference $2^{s+1}(a-b)$. Expanding a product one factor at a time now shows

$$P(N,2^{s+1}a,r)=1+2^{u-s}Q(a),\qquad r\le2^s,$$

where $Q$ has controlled variation. [BlockProduct](BlockProduct.lean) proves this without treating any even denominator as a unit.

The next step is where the improved bound comes from. For $u\ge s+2$, [Perturb](Perturb.lean) proves

$$W_s(a)=H_s(a)+2^{u+s-2}E_s(a),$$

with controlled variation of the error $E_s$. At zero the error vanishes. To pass from $s$ to $s+1$, split the block. The left product through $2^{s+1}$ multiplies the entire right half. Subtract the harmonic sum of the same block.

- The errors from the two halves add. Their normalized sum is twice an integral average with controlled variation. This gains the required extra factor of two.
- The product correction contains $2^{u-s-1}$. It multiplies the right half, which contains $2^{2s}$ and has controlled variation after this factor is removed. The combined exponent is $u+s-1$, exactly the next required exponent.

Now $u\ge s+3$ puts the error at least one binary place above $2s$. Thus $W_s(a)$ contains exactly $2s$ factors of two.

## 5. Reassembling the count

For $N=n+1$ the products $P(N,0,r)$ equal $(-1)^r\binom nr$ in the range used here. If $r<2^u$ they are odd because every $N/i$ in the product is even. Pairing the adjacent terms in the original legal count gives

$$S_k(n)=N\sum_{j<M}\frac{P(N,0,2j)}{2j+1}.$$

Write $M=2^t w$ with $w$ odd. Split into $w$ aligned blocks. Each contributes an odd initial product times $W_t(a)$, hence exactly $2t$ twos. Adding an odd number of such terms preserves that exact valuation. Multiplication by $N$ adds $u$. [Meter](Meter.lean) and [Depth](Depth.lean) check this step with the original recursive binomial counts.

Putting $N=0$ instead makes every product one. We can use arbitrarily high $u$ as a lower bound on its divisibility. The same block sum now gives exactly $2t$ twos in the odd reciprocal sum. Multiplication by the old odd denominator changes nothing. [OldNumerator](OldNumerator.lean) checks the identity with the earlier weighted recurrence.

## 6. Controls and remaining question

At seven swaps and 31 runs, the formula gives $5+2\cdot2=9$ trailing zeroes. If we allow $u=t+2$ instead, seven swaps and 15 runs would predict 8 where the actual answer is 14. Dropping $k<2^u$ fails at nine swaps and 23 runs, predicting 3 where the actual answer is 4.

The divisor rule leaves only finitely many rows for every fixed odd allowance. To decide a surviving row, check that its actual count is a power of two and overflow is possible. Establishing that no later row survives simultaneously for all odd allowances from five up remains open.
