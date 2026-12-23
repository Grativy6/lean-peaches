# A broken prediction and a complete answer

[Experiment](index.html) · [Summary](README.md) · [Replay map](MAP.md)

## 1. The distinction that matters

Write $S_k(n)=\sum_{j=0}^k\binom nj$. For $n>k$, the shared warning forces another bit exactly when $S_k(n)$ is a power of two. The first hit is $n=2k+1$, with count $4^k$. At every later hit the count must therefore be divisible by $2^{2k}$. Many other integers are divisible by the same power. That weaker condition alone will often let us exclude everything but halfway.

In the earlier odd-allowance work, every hit at odd $k\ge5$ satisfies $n+1\le2L_k$, where $L_k$ is the least common multiple of 1 through $k$. This size bound includes the halfway row. It is distinct from a claim that $n+1$ divides $2L_k$.

## 2. A short list can cover an unbounded question

Consider the polynomial $F(n)=k!S_k(n)$. It is monic of degree $k$, since the coefficient of $n^k$ in $\binom nk$ is $1/k!$. [MonicSamples](MonicSamples.lean) constructs it directly from falling factorials over the 2-adic integers. In that ring an odd integer is a unit. For a nonzero integer $a$, $v_2(a)$ denotes the number of trailing zero bits of its absolute value.

Suppose we supply $k$ distinct natural rows $r_i$ satisfying $2^b\mid S_k(r_i)$. Define their individual costs and a ceiling

$$v_i=\sum_{j\ne i}v_2(r_i-r_j),\qquad V\ge\max_i v_i.$$

Let $w$ be any number with $2^w\mid k!$ and suppose $Q=b+w-V>0$.

**Every row with $2^b\mid S_k(n)$ agrees with some $r_i$ modulo $2^Q$.**

To prove this, suppose n disagrees with every witness at this precision. Add n to the list. Each old distance product gains at most $Q-1$ factors of two. For n, choose a witness $r_i$ sharing the most low bits with n. For every other $r_j$, the difference $n-r_j$ divides $r_i-r_j$ in the 2-adic integers. Indeed it divides both $n-r_i$ and $n-r_j$. Thus the new point’s distance product has at most $V+Q-1$ factors of two as well. See [Crowding](Crowding.lean).

We now have $k+1$ distinct points. At every point $a$, its interpolation denominator $D_a=\prod_{z\ne a}(a-z)$ satisfies $2D_a\mid F(a)$. Write $F(a)=2D_a c_a$. Then

$$2\sum_a c_a\prod_{z\ne a}(X-z)$$

is a polynomial of degree at most k agreeing with F at all $k+1$ points. They must be equal. Its leading coefficient is divisible by two, whereas F has leading coefficient one. This contradiction proves coverage. The [finite checker](DeepList.lean) verifies each distance product and count with ordinary integers.

### 137 swaps

The [checked list](All137.lean) has 137 rows. Every count has at least 274 trailing zero bits. Here $w=134$ and $V=135$ is attained. Coverage therefore preserves **273 low bits**. Reducing every witness modulo $2^{273}$ leaves exactly one ending below $2^{266}$, namely 275. Every possible hit lies below $2^{199}$ by the independently verified LCM bound. Halfway really does win.

This proves two different things. The 274-zero test selects precisely 275 for $n<2^{266}$. The warning itself costs an extra bit precisely at 275 over **all** natural n. The large witness rows illustrate why these two claims have different domains.

## 3. Accounting for two missing places

At 91 and 123 the search supplied $k-2$ witnesses. Put $P(X)=\prod_i(X-r_i)$ and $P_i=P/(X-r_i)$. Let $B=2k+w$ and $E=B-V$. At each node the count test lets us write $F(r_i)=2^E P_i(r_i)c_i$. Subtract the corresponding interpolation polynomial. It vanishes from the difference at every node, giving

$$F(X)=P(X)H(X)+2^E\sum_i c_iP_i(X),\qquad \deg H\le2.$$

[MissingTwo](MissingTwo.lean) proves this factorization. The coefficients of H can stay private to the proof. Three low-precision evaluations determine what we need.

Suppose a qualifying n misses every witness modulo $2^{E-16}$. The nearest-point argument gives $P(n)\mid2^{B-17}$ in the 2-adic integers. Also $n-r_i\mid2^{E-17}$ for every i. Consequently $2^{17}P(n)$ divides both $F(n)$ and each correction term. After cancellation, $2^{17}\mid H(n)$. This is [PairCover](PairCover.lean).

We can disprove that last condition directly. At 0, 1 and 2, compare $F(j)$ with $P(j)((j+a)^2+c)$. Check enough low bits to pay for the factors of two in $P(j)$ before dividing. The resulting values of H match the model to 18 bits. Twice a polynomial of degree at most two at any nonnegative integer is an integer linear combination of those three readings, so 17 bits survive at every n. [ProbeThree](ProbeThree.lean) proves this step.

| k | Witnesses | E | a | c | Guaranteed ending |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 91 | 89 | 174 | 23,797,942 | 4,096 × 6,491 | 158 bits |
| 123 | 121 | 238 | 30,838,518 | 16,384 × 569 | 222 bits |

If $(n+a)^2+c$ were zero modulo $2^{17}$, divide out six or seven pairs of twos respectively. A square would have to be 5 or 7 modulo 8. Neither is possible. [PairDecision](PairDecision.lean) and [TwoPairs](TwoPairs.lean) supply the checks. Again only the halfway ending fits.

[Through137](Through137.lean) joins those proofs, 59 full witness lists, the earlier small classifications and three fresh evaluations of the earlier two-reading procedure. All odd allowances from 1 to 137 are covered.

## 4. The comparison that led here

Choose $p=2^u$, an odd multiplier x and $k=dp+2r-1$, with $d\ge1$, $1\le r\le p/2$. Let $t=v_2(r)$ and assume $u\ge t+3$. Measure $A(x)=S_k(px-1)$. Set $g=\lfloor\log_2(d-1)\rfloor$ for $d\ge2$ and zero for $d=1$. Write $W=2^{g+1}$. Compare x and y with the same odd remainder i modulo W.

For $1\le i\le d$, set $C_i=d\binom{d-1}{i-1}$ and $\delta_i=v_2(C_i)$. Whenever $2t+1+g\le2u-2+\delta_i$, the exact rule for distinct inputs is

$$v_2(yA(x)-xA(y))=u+2t+v_2(x-y)-\delta_i.$$

[RootComparison](RootComparison.lean) states the corresponding equivalence of observable binary digits. To see the ingredients, pair adjacent binomial coefficients and group into complete blocks of $p/2$ pairs followed by r pairs.

1. The exceptional denominators $p,2p,\ldots,dp$ contribute precisely the signed binomial factor $(-1)^d\binom{x-1}{d}$. [Blocks](Blocks.lean) proves the extraction by multiplying through at each crossing, even where pointwise division would fail.
2. After removing the row factor $px$, the tail is $2^{2t}(-1)^d\binom{x-1}d$ times an odd function whose change is divisible by $2(x-y)$. Every complete block carries at least $2u-2$ factors of two before its signed binomial multiplier. The variation of that multiplier costs at most g bits by Vandermonde’s identity. Only indices below d occur in the earlier blocks. This last fact preserves the endpoint.
3. Locally the integer identity
   $$C_i\binom{x-1}d=(x-i)\binom{x-1}{i-1}\binom{x-i-1}{d-i}$$
   isolates the vanishing factor for $x>i$. At $x=i$ the left side is zero. The two remaining factors are odd for $x>i$ in this class. Their variation costs at most g bits, paid for by $W\mid x-i$. [LocalRate](LocalRate.lean) keeps the exact leading bit.
4. If $i>d$, the tail instead has exact depth $2t+v_2\binom{i-1}d$ whenever $2t+g<2u-2$. In that regime it cannot reach the required low zeros. In each remaining class the comparison forces any two candidates to agree beyond their permitted size. [RowsPerBlock](RowsPerBlock.lean) gives at most $\lceil d/2\rceil$ possible winning rows in the specified layer whenever $d\le2^{2u-2-2t}$.

### One observation at the edge

At the first extra bit of cost, $2t+g=2u-2+\delta_i$, the earlier blocks can cancel the leading bit. [FirstOrder](FirstOrder.lean) compares the shifted binomial factors. [CommonSlope](CommonSlope.lean) proves that, after scaling by $C_i$, the leading coefficient is common to all pairs in a class modulo an even correction. Thus the single pair $i,i+W$ decides whether every pair follows the rule or every distinct pair waits longer. The amount of extra delay can vary.

With $u=3$, $r=1$, the uniform cutoff is **exactly sixteen**. At $d=17$ the allowance is 137. Endings 1 and 17 modulo 32 are late. The other seven odd endings up to 17 are on time. [SharpCut](SharpCut.lean) proves both directions. The prediction fails, while the separate polynomial argument in Section 2 still resolves the original question.

## Unresolved

The block formula requires the displayed hypotheses. The interpolation proofs use supplied finite lists. Neither gives a uniform classification for arbitrary k. The remaining even cases require separate work.
