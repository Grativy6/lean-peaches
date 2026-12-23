# From a centered count to a binary signal

[Reader](index.html) · [Guide](README.md) · [Proof map](MAP.md)

## 1. Center the original count

Write $S_k(n)=\sum_{i=0}^k\binom ni$. A paid warning, or hit, means $k<n$ and $S_k(n)=2^b$ for some natural b. Set

$$x=2n-k+3,\qquad P_k(x)=2^k k! S_k(n).$$

The construction keeps integer coefficients throughout. Fix k. Start with $F_0=T_0=1$ and form

$$F_{j+1}=(X+k-3-2j)F_j,\qquad T_{j+1}=F_{j+1}+2(j+1)T_j.$$

At $X=x$, the two values are $2^j j!\binom nj$ and $2^j j!S_j(n)$ respectively. This follows by counting a subset with one member distinguished, and then adding the last column. Thus $T_k=P_k$ at the shifted row. In [the code](CenterShift.lean), index i denotes the coefficient of $X^{j-i}$.

The coefficient of $X^k$ is 1 and that of $X^{k-1}$ is zero. For $k\ge3$ the next two coefficients give

$$P_k(X)=X^k+\frac{k(k-1)(23-k)}6 X^{k-2}+8k(k-1)(k-2)X^{k-3}+\cdots.$$

The second correction formula also holds at k = 2. For intuition, separate $\binom{n+1}k$ by Pascal addition. Its symmetric offsets contribute $-k(k-1)(k+1)/6$ at degree $k-2$. The remaining count contributes $4k(k-1)$ there. Their sum gives 23. [The formal proof](FirstTerms.lean) uses coefficient recurrences at every intermediate stage.

### What the sign controls

Let r be 2 except at k = 23, where it is 3. Let A be the coefficient at index r. Then $A\ne0$ for every $k\ge2$. Every coefficient at index i has absolute value at most $B^i$ with $B=k(3k+5)$. For $x\ge B$, multiplying each term after index r by x bounds its size by $B^{r+1}x^{k-r}$. Thus if

$$x\ge 4(k+1)B^{r+1},$$

the error after $x^k+Ax^{k-r}$ is at most $x^{k-r}/4$. This is an explicit sufficient threshold. [The direction proof](Direction.lean) places $P_k(x)$ strictly between $(x-1)^k$ and $(x+1)^k$, above $x^k$ through k = 23 and below from k = 24.

For $2\le k\le23$ the positive sign actually holds for all positive integer x. At k = 24 the exact switch is between 1,101 and 1,102 in x. The shifted values at rows 561 and 562 are 1,101 and 1,103. [FirstTurn](FirstTurn.lean) combines a finite lower check with a sign certificate on the entire remaining half-line.

## 2. Compare any two branches

Take two hits beyond the general threshold with centers $x<y$ and exponents differing by $kg$, $g>0$. Put $q=2^g$. Then $P_k(y)=q^kP_k(x)$. The relative error estimate makes $y=qx$ impossible. Scaling the first correction by $q^k$ instead of $q^{k-r}$ changes its size by at least four, more than the error allows. The direction of the correction then forces $y>qx$ through k = 23 and $y<qx$ thereafter.

Write $M=\max(y,qx)$. Distinct positive integers have k-th powers at least $M^{k-1}$ apart. The signed discrepancy between the two powers here is smaller than $2|A|q^rM^{k-r}$. Cancel the common factor and use $qx\le M$. The [result](Residues.lean) is

$$x^{r-1}<2|A|q,\qquad x^r<4|A|y.$$

In particular the bound is cubic at 23. It is a restriction on a hypothetical pair of hits. It leaves the existence of such a pair open.

## 3. Why parity suffices at sixteen

For k = 16 we can compare even more pairs by approximating several roots of the same polynomial. Let $H$ denote the integer polynomial part and $p$ the order of the root. The formal checks use only the integer inequalities

$$0<x^dH(x)+l,\qquad (x^dH(x)+l)^p < x^{dp}P_k(x) < (x^dH(x)+u)^p.$$

Thus the positive p-th root lies between $H(x)+l/x^d$ and $H(x)+u/x^d$.

| k | p | d | H | l | u | First row from which this holds forever |
| ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 16 | 16 | 1 | x | 17 | 18 | 1,701 |
| 23 | 23 | 2 | x | 3,696 | 3,697 | 80,728 |
| 16 | 8 | 1 | x² + 35 | 3,360 | 3,361 | 47,312 |
| 16 | 4 | 1 | $H_4$ | 5,053,440 | 5,053,441 | 53,189,133 |
| 16 | 2 | 1 | $H_8$ | −1,483,659,018,241 | −1,483,659,018,240 | 52,691,639,992,343 |

$$H_4(x)=x^4+70x^2+6720x+190393,$$

$$H_8(x)=x^8+140x^6+13440x^5+385686x^4+11047680x^3+284569900x^2+5648791680x+57444510641.$$

To check a polynomial inequality on an entire half-line, subtract the two sides in the desired direction. Evaluate by Horner's rule at the lower endpoint. If each intermediate value is nonnegative and the final value is positive, all intermediate values can only increase at larger positive inputs. [VerifiedBands](VerifiedBands.lean) certifies both sides. [ThresholdsHere](ThresholdsHere.lean) checks that the preceding row fails for each stated band. Sharpness refers to these particular polynomials and constants.

The four polynomial parts at 16 take values divisible by 1, 4, 64 and 114,688 respectively on the odd grid. [Grid](Grid.lean) expands them in integer multiples of $\binom tj$ with $x=2t+1$. The quotients are odd. The first two grid points alone preclude any larger common divisor.

Suppose two additional hits have exponents differing by $pg$, with $q=2^g$. The p-th roots then scale exactly by q. Cross multiplication puts $H(y)-qH(x)$ strictly between $ql/x^d-u/y^d$ and $qu/x^d-l/y^d$. At the square root both corrections are negative. Change the sign of the difference. The resulting positive gap is a multiple of 114,688 and it gives

$$114688 x < 1483659018241 q.$$

In particular if $v=\lfloor\log_2 n\rfloor$, then $v\le g+22$. The same calculation for p = 4, 8 and 16 gives $v\le g+15,g+8,g+3$ respectively. [FourScales](FourScales.lean) uses the earlier 16-swap theorem to put every possible hit after 33 past all the numerical thresholds.

Within a window $2^v\le n<2^{v+w}$, any two additional hit exponents differ by at most $16w$. Thus the p residue labels suffice whenever $16w<p(v-s)$ for the corresponding offset s. [TaggedWindows](TaggedWindows.lean) proves the injection. At $v=33,554,432$, a single bit distinguishes all possible hits across 4,194,301 successive binary lengths. This is a guaranteed window size. It may be smaller than the largest valid one.

## 4. One hit forces a run of ones

Set $C=2^{16}16!=1,371,195,958,099,968,000$. For an additional hit, $P_{16}(x)=C2^b$. The earlier check below $2^{8192}$ gives $x\ge2^{64}\cdot1,483,659,018,241$. The square-root band now forces

$$\left\lfloor 2^{64}\sqrt{C2^b}\right\rfloor=2^{64}H_8(x)-1.$$

This integer ends in 64 ones. Split the exponent as $b=j+2s$, with $j=0$ or 1. Each side uses only the digits of $\sqrt{C2^j}$. More precisely, put $R_j(D)=\lfloor 2^D\sqrt{C2^j}\rfloor$. Once $D\ge s+64$, shifting $R_j(D)$ down by $D-s-64$ bits gives the integer above. So one contiguous window of 64 ones is necessary.

For $n<2^U$, the proved bounds give $b<16U$. It is sufficient to take $D=8U+64$. With $U=33,554,432$ this is 268,435,520 fractional digits in each word. The proof checks the integer square bounds $y^2\le C2^{j+2D}<(y+1)^2$ for each generated y. The digit generator uses successively doubled precision. No general convergence assumption is required.

A mask starts with the word itself. Each step intersects the previous mask with a copy shifted by the previous block width. Six steps test every starting position of a 64-bit block, including all overlaps. Both masks vanish. [TwoStreamsHere](TwoStreamsHere.lean) and [BeyondMillion](BeyondMillion.lean) combine this with the earlier lower bound. [RecordPositions](RecordPositions.lean) also checks exact masks for lengths 27 and 28, each with a single set bit. A longer run would yield two adjacent starts.

## 5. What any later hit must leave

Let $t=\lfloor\log_2 n\rfloor-40$. At scale $2^{t+2}$ the square-root correction is strictly between 1 and 3 in magnitude. Therefore the integer part is $2^{t+2}H_8(x)$ minus either 3 or 2. Also $H_8(x)$ is $2^{14}$ times an odd integer. In the corresponding stream, read from high to low, the suffix consists of a zero, then $t+14$ ones, then 01 or 10.

By the new cutoff, $t+14\ge33,554,406$. [TheRun](TheRun.lean) states the exact pattern and bit positions. The zero before the block is a certified boundary. The pair 10 extends the run by one, while 01 ends it immediately.

## Unresolved

A run is a necessary condition. A found run alone would leave the candidate to be tested. The finite prefix cannot exclude all later runs. An all-row conclusion still needs a way to control the infinite continuations, or another obstruction.
