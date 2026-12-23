# What forces the count?

[Reader](index.html) · [Guide](README.md) · [Proof and replay map](MAP.md)

## 1. A single possible exponent, a single possible row

Write $S_k(n)=\sum_{j=0}^k\binom nj$ and $T=\binom nk$. A paid warning is possible precisely when $k<n$ and $S_k(n)=2^b$. The halfway hit is $n=2k+1$, $b=2k$. A previous theorem excludes all other positions through $3(k+1)$ for positive k. At k = 0 every positive n is a hit.

For every later hit, $2k<b<n-1$. Strict growth gives the lower bound. Complementation pairs the sum through k with the sum through $n-1-k$, and the latter is strictly larger.

For $n>3k$, $k>0$, put $g=n+1-2k$. The outer term bounds the entire count by

$$T<S_k(n),\qquad g(S_k(n)-T)<kT.$$

Indeed, charge $(n-j)\binom nj=(j+1)\binom n{j+1}$ across the first k terms. This gives $(n-k+1)S_{k-1}(n)\le k(S_k(n)-1)$. Substitute $S_{k-1}(n)=S_k(n)-T$. The possible count lies in the integer interval

$$I=[T+1,T+W],\qquad W=\left\lfloor\frac{kT-1}{g}\right\rfloor.$$

The strict upper inequality matters. Since $S_k(n)<2T$, the only possible exponent is $\lfloor\log_2 T\rfloor+1$.

For $k\ge2$, Pascal addition gives $S_k(n)=\binom{n+1}k+S_{k-2}(n)$. Also $S_{k-1}(n)<2\binom n{k-1}$. Expanding $\binom{n+2}k$ twice now gives

$$\binom{n+1}k<S_k(n)<\binom{n+2}k.$$

Thus a given exponent yields at most one possible later row. Binary search locates the largest index m with $\binom mk\le2^b$, then tests $m-1$. Equality with the lower coefficient is a failed strict bracket. In a window $n<2^d$, any later hit has $2k<b\le dk$ because $T\le n^k<2^{dk}$. Start the binary search at 1 so the endpoint $n+1=2^d$ is included. Setting $d=2k-1$ covers the whole problem at each odd $k\ge3$ by the earlier stopping theorem.

## 2. Agreement without a possible exponent

The earlier modular clock test uses a modulus m coprime to $2k!$. If $r=n\bmod m\le k$, reducing the cleared polynomial and canceling $k!$ gives $S_k(n)\equiv 2^r\pmod m$. A power exponent b must therefore equal r modulo the first positive period of doubling.

At seven swaps and row 27 the only speaking moduli are 1, 11, 13 and 23. The unit is silent about b. The other three require residues 5 modulo 10, 1 modulo 12 and 4 modulo 11. All solutions are 565 modulo 660. Every pair is compatible and no solution fits the row. This argument is independent of the degree screen, which also drops the row. See [TwentySeven](TwentySeven.lean).

## 3. Let the references go through zero

Set $L=\operatorname{lcm}(1,\ldots,k)$. For each reference $i\in[-a,k]$ record $Lx\bmod(n-i)$ for a proposed count x. The predicted answer is $LS_k(i)\bmod(n-i)$.

- For $0\le i\le k$, $S_k(i)=2^i$.
- For $i=-t$, $t>0$, $S_k(-t)=\sum_{j=0}^k(-1)^j\binom{t+j-1}{j}$.

The multiplier handles moduli sharing factors with $k!$. First, $n\mid L\binom nj$ for $1\le j\le k$ by the marked-subset identity and $j\mid L$. Therefore $n\mid L(S_k(n)-1)$. Moving both inputs forward by Pascal addition gives the nonnegative references. Moving backward by $S_{j+1}(-t-1)=S_{j+1}(-t)-S_j(-t-1)$ gives every negative reference. [Anchor](Anchor.lean) proves each test directly.

## 4. When do all of these tests suffice?

Put $M_a=\operatorname{lcm}(n-k,\ldots,n+a)$. Two counts have the same record exactly when $M_a\mid L(x-y)$. The possible values on one receipt are spaced by

$$D_a=M_a/\gcd(M_a,L)=M_a/L.$$

The last equality holds because the consecutive block contains a multiple of every positive integer through k.

The mass of a consecutive block of s + 1 integers ending at u is $(u-s)\binom us$. It divides every common multiple of the block. For the induction, take a block ending at $u+1$ with $s+2$ terms. Its two overlapping subblocks divide a common multiple x through their masses. Multiply those divisibilities by $u+1$ and $u-s$ respectively. Both resulting masses equal $s+1$ times the full mass. Subtraction and cancellation give the result. See [Consecutive](Consecutive.lean).

At $a=2k$ the mass is $(n-k)\binom{n+2k}{3k}$. This is at least $LT$. In fact $\binom{n+2k}{3k}\ge4^k T$. Pair the successive growth factors from opposite ends. Their denominators x and y sum to $4k+1$, and their numerators are $x+u$ and $y+u$ with $u=n-k$. The condition $x+y\le2u$ gives $(x+u)(y+u)\ge4xy$. Also $L\le4^k$ by the earlier LCM bound.

Two distinct allowed counts have difference smaller than T. Their scaled difference cannot be a nonzero multiple of a mass at least $LT$. This proves sufficiency. [Outside](Outside.lean) and [Quotes](Quotes.lean) give two executable decision procedures. The second stops as soon as the receipt distinguishes every count in I.

## 5. The exact price and where the binomial coefficient disappears

Each residue class modulo $D_a$ meets I at most $\lceil W/D_a\rceil$ times. Starting at the left endpoint realizes that many values. Encode the quotient after subtracting the left endpoint and dividing by the spacing. This and the remainder recover the count. If m labels cover less than W positions, the first $m+1$ spaced values force a collision. The minimum number of private labels for a reader of arbitrary allowed counts is exactly $\lceil W/D_a\rceil$. The actual receipt can have one fewer possibility. [Private](Private.lean) and [FibrePrice](FibrePrice.lean) prove both sides and give explicit ranks.

Define

$$P=\prod_{i=0}^k\gcd(n-i,L),\quad H=\frac{k!L}{P}.$$

Remove $\gcd(n-i,L)$ from each $n-i$. The remainders of the factors are pairwise coprime because every common divisor of two original moduli divides their distance and hence L. Their product equals $D_0$. Multiplying by P shows $PD_0=k!(n-k)T$. The block mass divides $LD_0$, so H is an integer with $LD_0=H(n-k)T$.

The key strict estimate is $gL<T$. For $k\ge3$, the earlier LCM bound $32L\le3\cdot4^k$ and the recurrence for the central term give $3kL<\binom{3k}k$. The proof checks k = 3 and 4 separately. From k = 4 onward each step in the central term grows by at least six. The ratio $\binom nk/n$ is nondecreasing in n. The cases $k=1,2$ are handled directly. [Rounding](Rounding.lean) records the inequalities.

Multiply the condition $W\le mD_0$ by gL and use the identities above. Because $gL<T$, the strict endpoint and floor cannot change the test across an integer step. The exact condition reduces to

$$kL\le mH(n-k)g.$$

Thus the label price before any negative reference is $\lceil kL/(H(n-k)g)\rceil$. There is no large binomial coefficient in this expression. H repeats whenever n is advanced by a multiple of L.

Each further step from a to $a+1$ multiplies the spacing by

$$J_a=\frac{n+a+1}{\gcd(n+a+1,\operatorname{lcm}(1,\ldots,k+a+1))}.$$

The common divisor with the old block depends only on distances to its entries. [OneStep](OneStep.lean) proves the formula including repeated moduli factors. Multiply the denominator of the label price by the product of these gains to obtain the exact price at depth a. Negative checks are consecutive. This counts the private information needed after the chosen checks. It does not minimize the work of an arbitrary algorithm.

## 6. The last two squares

The same multiplier H is the least positive integer making every $\binom kj$ divide $H\binom nj$. For each j the shorter block mass satisfies

$$\binom nj\,(n-k)\binom{n-j}{k-j}=(n-k)\binom nk\binom kj.$$

A multiple of the full block LCM is divisible by all these shorter masses. Conversely each shorter mass contains the factor $n-j$. The two directions give [the column test](WholeRows.lean).

Once $2(n-k)g\ge kL$, an ambiguous interval forces $H=1$. In particular $k\mid n$ by column one. Once $(n-k)g\ge kL$, ambiguity is impossible. At 16 swaps the last ambiguous row is 3,136 and the simple bound starts at 3,420. Only the next 17 multiples of 16 require checking. At 17 swaps the corresponding endpoints are 14,161 and 14,458. Again exactly 17 multiples remain. All fail the necessary column test. A rival to the actual count exists at each lower endpoint.

The [finite list checks](TablePrices.lean) cover all earlier rows starting at $3k+1$. [CensusPrice](CensusPrice.lean) attaches the infinite tails. Row 83 at 17 swaps is the sole case in these two studies where some count can have a rival while the actual count has none.

## Unresolved

Exact count recovery can settle a proposed value. It does not put a last bound on every possible winning n. The power-of-two question for all even allowances still needs an effective argument on the infinite tail.
