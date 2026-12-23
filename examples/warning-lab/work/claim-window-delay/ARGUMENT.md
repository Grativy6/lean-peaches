# First changes, clock conflicts and the missing bit

[Guide](README.md) · [Lean files](MAP.md) · [Reader](index.html)

## 1. The original question

Let $k$ be the allowance and $n$ the number of labeled runs. There are $S_k(n)=\sum_{j=0}^k\binom nj$ subsets of at most $k$ swaps. Every such subset must be distinguishable. When $n>k$, one more report covers all overflow cases. The optimal fixed width increases exactly at a power of two. We call that a hit.

The halfway row $2k+1$ is a hit. Complementation pairs each legal subset there with an illegal one, so the legal count is $2^{2k}$. No earlier hit is possible. For $k>0$ the counts increase strictly. Consequently a hit must set a strict record for $z(n)=v_2(S_k(n))$, the number of trailing zeros in the count.

## 2. How long can the first change take?

A branch at level $d$ starts at $0\le r<2^d$. Its rows are $r+2^d i$ for $i=0,1,\ldots$. Let $j$ be the first positive offset where $z$ differs from its starting value. Set $j=0$ if it never changes.

Use the integer polynomial $P(X)=k! S_k(r+2^d X)$. Divide all its coefficients by the largest common power of two and reduce modulo two. Let $e$ be the degree left. The multipliers used to clear denominators and normalize shift all valuations by the same amount.

**The first change has $j\le e$.** Here is the key point behind [the local test](Preserve.lean). For a normalized integer polynomial $Q$ of reduced degree $e$, suppose $2^b$ divides the first $e+1$ values of $w Q$ for some fixed integer $w$. Then it divides every value on the nonnegative integers.

To prove this, keep an extra factor $L_i(X)=wX(X-1)\cdots(X-i+1)$. At step $i$, the samples yet to check start at $i$. The value $L_i(i)=wi!$ divides $L_i(n)$ at every nonnegative integer $n$ because $L_i(n)=wi!\binom ni$. Subtracting the sampled constant $Q(i)$ therefore costs no divisibility. Factor $Q(X)-Q(i)$ by $X-i$ and put this factor into $L_{i+1}$. When the reduced degree is positive it drops by exactly one. At reduced degree zero, every value of the normalized polynomial is odd. Cancel that odd factor at $i$, then use $L_i(i)\mid L_i(n)$ once more.

Now suppose the tested depths all equal $a$ for the unscaled count. The counts then agree modulo $2^{a+1}$. After scaling, apply the divisibility result to the differences from the first sample with the corresponding shifted modulus. Subtracting the constant preserves every positive reduced degree. A nonzero constant reduction gives identical depths directly. This proves the first-change claim.

## 3. A shared bound, and the effect on hits

Room A proved that the two children together have reduced degree at most the parent’s. After normalization, the child degrees are bounded by the root multiplicities at zero and one of the reduced polynomial. The initial polynomial is monic of degree k. Write $A_d$ for the sum of the reduced degrees at level $d$. Then

$$\sum_r j_r\le A_d,\qquad A_{d+1}\le A_d\le k.$$

A **hidden** branch has $j_r\ge2$. A hit in $[2^d,2^{d+1})$ would have to occur at $r+2^d$ and set a depth record. Its branch therefore has $j_r=1$. Distinct hits in this band have different remainders. For any set of such hits,

$$\#\text{hits in the set}+2\#\text{hidden branches}\le A_d.$$

For $k=3$ at depth three the varying branches have remainders 2 and 7, with first changes 1 and 2. The latter rules out 15 in this band but keeps 23 in the next. At 46 the branch at 10 modulo 128 has degree two and depth ten forever. Its child degrees are zero. Thus $A_d\le44$ from depth eight onward. A positive degree can be an overestimate.

### A common finite level

[The exact accounting](Shrink.lean) shows that the level decrement equals the sum of all local losses. Room A’s forcing theorem can refine any prescribed low bits of k to guarantee a loss of two at some later split. After choosing such a split, extend the prescribed digits through at least its depth plus one. Apply the theorem again. Each loss now happens strictly later. Induction gives the following result.

For any $h,r,b$ with $b<2^r$, there is a width $p\ge r$ and $R<2^p$ such that every $k\equiv R\pmod{2^p}$ has $k\equiv b\pmod{2^r}$ and $A_d+2h\le k$ for all $d\ge p$. This controls every later band at a common finite depth. The [combined theorem](HitTransfer.lean) also bounds all late hits together. It uses the previous injection into distinct binary roots for $k\ge16$ and rows satisfying $\lfloor\log_2 n\rfloor\ge\mathrm{Window.Roots.bound}(k)$. The number of those roots is at most $A_p$. This latter threshold on rows is distinct from the common depth $p$.

## 4. What the program asks for

The [coefficient program](Tape.lean) builds the translated falling factorial and cleared sum by a pair of recurrences. The [degree calculation](TapeDegree.lean) takes the trailing zeros of the gcd of the absolute coefficients. The highest index with that exact valuation is the reduced degree. This avoids relying on a supplied branch list.

The tree keeps positive-degree branches. Each level needs at most k final row tests, one per surviving branch. For odd k at least three the previous cutoff gives $n<2^{2k-1}$. No row through $2k+1$ needs a test. Dropping the first $\lfloor\log_2 k\rfloor+1$ bands leaves at most

$$k\bigl(2k-2-\lfloor\log_2 k\rfloor\bigr)$$

power flags. Further filters can reduce the list. The theorem prices the final reader. Computing coefficients, consulting a divisor and checking the clocks are real work. In particular the constant coefficient already holds a scaled count.

## 5. Two clocks can contradict one another

Choose a modulus $m$ coprime to $2$ and $k!$, and certify the first positive return $c$ for $2^c\equiv1\pmod m$. Whenever $r=n\bmod m\le k$, polynomial congruence and cancellation of $k!$ give

$$S_k(n)\equiv S_k(r)=2^r\pmod m.$$

If $S_k(n)=2^b$ at or beyond halfway, then $b\ge r$. Cancel $2^r$ and divide the exponent difference by $c$. Minimality of the first return forces $b\equiv r\pmod c$. Thus two clocks of periods $c_1,c_2$ must agree modulo $\gcd(c_1,c_2)$.

At $k=17,n=38$, the moduli 19 and 37 give remainders 0 and 1. The periods are 18 and 36. Both remainders are in the known prefix, so the same exponent would have to be 0 and 1 modulo 18.

The earlier odd divisor theorem gives $n+1\mid12,252,240$ at 17 swaps. There are 480 factors and 451 rows past halfway. [Eighteen clocks](Seventeen.lean) exclude all of these using only factorial coprimality, remainders and periods. The separate [tree proof](End17.lean) takes 474 candidates down to 21 by the divisor test. Clocks 19, 37 and 67, of periods 18, 36 and 66, exclude all 21. Both arguments share the same divisor and clock lemmas.

## 6. The two minimums

A panel succeeds when each selected row has some conflicting pair on the panel. A pair covering all 21 would have to use two moduli at most 38. Requiring both to apply at 41, 47, 69 and 142 leaves only 1 and 19 among moduli coprime to 17!. Modulus 1 has period one and cannot conflict. Two copies of 19 agree.

Now consider any trio covering 38, 47 and 142. Move a conflicting pair on 38 to the front. Both moduli are at most 38. A third modulus above 142 would be silent, so replace it by the neutral clock 1. All remaining possibilities fit a finite menu with exact, unique periods. [Lean checks](Identification.lean) that only a permutation of the original trio survives, ruling out the neutral replacement as well.

Any pair of the 21 rows is covered by at least one of four other trios. [Lean checks those witnesses](ThreeRows.lean), even for a repeated row. Thus three clocks are necessary and sufficient, and three successful row tests are necessary and sufficient to identify the winning trio among valid trios.

[The survey](keys.py) separately counts all identifying triples of distinct rows. Any modulus beyond the largest candidate, 1,039, can again be replaced by 1. There are 187 admissible moduli in range and 1,107,414 unordered panels allowing repetition. The alternative panels give 216 distinct rejection patterns. Testing the 1,330 ways to choose three rows leaves 28 identifying sets. These totals are executable evidence.

## 7. The blind spot

At a step $n\to n+1$, a nontrivial clock with modulus $m>k$ advances without wrapping or changing applicability exactly when $m$ divides neither $n+1$ nor $n-k$. A sufficient condition for this to happen for all nontrivial valid clocks is

$$(n+1)(n-k)\mid(k!)^t$$

for some natural $t$, with $n\ge k$. Every applicable remainder then goes up by one. Every pairwise disagreement is unchanged. The period-one clock is harmless. This proves the equality of the conflict reports for 142 and 143, and separately 38 and 39 at k = 17. Replacing 67 with 61 misses exactly 142 and 143, so any identifying set needs one of those two.

Take $n=2k+1$ for odd $k\ge3$. The product becomes $2(k+1)^2$. Write $k+1=2u$ with both $2$ and $u$ dividing $k!$. The displayed condition follows. At halfway the count is $2^{2k}$. One row later it is strictly larger by monotonicity and strictly less than $2^{2k+1}$ by splitting off the central binomial coefficient.

[No decoder of the complete conflict table](NextRow.lean) can give the correct decision on both rows. Their last row bit suffices under that two-row promise. Individual clock positions, the exact row, the earlier divisor test and the branch coefficients are additional information.

## Unresolved

The fixed 17-swap certificate is complete. Whether a comparable finite collection of obstructions can uniformly dispose of every non-halfway candidate for all odd k ≥ 5 is open. No estimate here supplies a general last row for even k.
