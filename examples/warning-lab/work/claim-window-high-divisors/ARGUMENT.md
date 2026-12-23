# When the next bit is forced

[Try the experiment](index.html) · [Main result](README.md) · [Lean source map](MAP.md)

## 1. Where we are looking

There are $S_k(n)=\sum_{j=0}^k\binom nj$ possible sets of up to $k$ changes among $n$ labeled runs. A fixed-width code needs one message for each set. For $n>k$, reserving one shared warning for all larger sets raises the minimum width exactly when $S_k(n)$ is a power of two. Call this a hit. The earlier results in the pinned sources give

* $n\ge2k+1$ at a hit, with $S_k(2k+1)=4^k$.
* Hence $2^{2k}\mid S_k(n)$ at any hit, by monotonicity.
* For odd $k\ge5$ and $n>2k+1$, $n+1\mid2L$ where $L=\operatorname{lcm}(1,\ldots,k)$. At most one later hit misses the list $n+1\mid L$. That exception is impossible below $k=524{,}287$.

Now write $q=2^u$ for the largest power of two at most $k$. A divisor of $L$ that fails to divide $L/2$ contains the full power $q$. It has the form $qx$ with $x$ odd and $x\le L/q$. This identifies exactly the part of the ordinary list that would disappear by removing a single factor of two.

Assume $k$ odd and $k\ge9$. There is a unique $1\le r\le q/2$ with $k=q+2r-1$. We write $S(x)=S_k(qx-1)$. For $x=1$ this is $2^{q-1}$ because the allowed count covers the entire row. This first row is a reference for the calculation.

## 2. Compare the two products before evaluating the counts

Pair adjacent binomial coefficients. In the 2-adic integers set

$$M_r(x)=\sum_{j=0}^{q/2+r-1}\frac{1}{2j+1}
 \prod_{i=1}^{2j}\left(1-\frac{qx}{i}\right).$$

Then $S(x)=qxM_r(x)$ for $x>0$. For $i<2q$ the power of two in $i$ always divides $q$. Every division used in [WiderMeter](WiderMeter.lean) is legitimate.

The denominator $i=q$ contributes $1-x$. Every other factor is odd and changes by a multiple of $2(x-y)$ as the multiplier changes from $y$ to $x$. [CrossProduct](CrossProduct.lean) proves that any prefix reaching $q$ can be written $(1-x)U_x$, with $U_x$ odd and $2(x-y)\mid U_x-U_y$.

For odd $x,y$ the previously checked block comparison supplies the first half,

$$M_0(x)-M_0(y)=2^{2u-3}(x-y)\,z,\qquad z\text{ odd}.$$

We must still pay for the $r$ remaining terms.

### Most lengths

Let $t=v_2(r)$, where $v_2$ counts trailing binary zeros. When $t+3\le u$, the tail splits into an odd number of blocks of length $2^t$. Each block has a prefix $(1-x)U_x$. For the remaining sum within the block, the earlier wave estimates give $2^{2t}V_x$ with $V_x$ odd and $2(x-y)\mid V_x-V_y$.

After extracting $2^{2t}$, a block difference is

$$(1-x)(U_xV_x-U_yV_y)-(x-y)U_yV_y.$$

The first term is divisible by $2(x-y)$ and the second is an odd multiple of $x-y$. The odd number of blocks preserves the leading odd factor. The first half has higher depth. Therefore

$$M_r(x)-M_r(y)=2^{2t}(x-y)\,z',\qquad z'\text{ odd}.$$

See [Chunk](Chunk.lean) and [InsideSlope](InsideSlope.lean).

### The quarter and the half

Only $r=q/4$ and $r=q/2$ remain. Put $t=u-2$ and use blocks of size $2^t$. Now the response within each block is one bit stronger than a mere parity-independent estimate can resolve. We need the low two bits.

Write $Z_x(a)$ for the fresh sum at block address $a$, divided by $2^{2t}$. [QuarterBase](QuarterBase.lean) proves that $Z_1(a)$ is congruent modulo four to $h$, where $h=2$ at $t=1$ and $h=0$ thereafter. The address-zero calculation uses the previous halfway count. The two halves combine to force the same low bits at address one. The controlled variation $2(a-b)\mid Z_1(a)-Z_1(b)$ propagates both values to all addresses.

Comparing 1 and 0 shows the leading coefficient of $Z_x(a)-Z_y(a)$ is odd after extracting $x-y$. For odd $y$ this gives $Z_y(a)\equiv h+y-1\pmod 4$. The prefix formula now says a single added block changes the leading coefficient by

$$2-x-y-h\pmod4$$

after extracting $2^{2t}(x-y)$. This is [QuarterWave](QuarterWave.lean). The first half already contributes $2$ modulo four at this scale.

* **Quarter.** One added block gives $-x-y-h$ modulo four. The comparison is always at least one bit later than the ordinary formula predicts. It is exactly one bit later iff $x+y+h\equiv2\pmod4$. At $k=11$ this means different residues modulo four. Starting with $k=23$ it means matching residues.
* **Half.** Adding both blocks gives $2$ modulo four, since $x,y$ are odd and $h$ is even. The exact exponent in the normalized difference is $2u-3$ plus the depth of $x-y$.

[Boundary](Boundary.lean) gives these identities and [BoundaryBit](BoundaryBit.lean) states the observable test. In the earlier 90 quarter-block comparisons, all 90 missed the ordinary prediction. Exactly 39 were delayed by one bit and 51 by more. The proof quantifies over all positive odd multipliers.

## 3. Why a whole class has at most one winner

Write $e=2t$ in the regular case and $e=2u-3$ at the quarter and half. Use the required same residue modulo four at the quarter for $u\ge4$. For any two multipliers under this comparison, and any $d\ge0$, [Resolution](Resolution.lean) gives

$$yS(x)\equiv xS(y)\pmod{2^{u+e+d}}
\quad\Longleftrightarrow\quad x\equiv y\pmod{2^d}.$$

The size estimate $2^e(2L)<4^k$ holds here. For $u=3$ the first three cases use direct LCM checks, followed by the earlier bound from twelve. For $u\ge4$, use the earlier scale estimate at $d=u-4$, where $12\cdot2^d\le k$. Its savings $g(d)$ obey $2d\le g(d)+1$, enough since $e\le2u-3$. See [RoomBound](RoomBound.lean).

Thus $qx\le2L$ implies $x<2^{2k-u-e}$. Any two candidates with $2^{2k}$ dividing both counts agree modulo a power of two exceeding either candidate. They coincide.

At the quarter block the known halfway hit has $x=3$. For $u\ge4$ it takes the class congruent to 3 modulo four. The only class left is 1 modulo four. [ElevenControl](ElevenControl.lean) handles $u=3$ explicitly. Among odd $x\le6{,}930$ exactly $3,4067,4099$ pass the 22-bit requirement. Only 3 lies below the ordinary ceiling 3,465. The other counts have depths 22 and 25, yet neither count is a power of two.

## 4. Finding the row with one count per step

Start at $x_0=1$, $b_0=q-1$ required zeros and $d_0=b_0-u-e$ known low bits. The initial width is positive and is at least two in the remaining quarter class. At step $j$, a representative $x_j<2^{d_0+j}$ passes at precision $b_0+j$.

The only lifts one bit wider are $x_j$ and $x_j+2^{d_0+j}$. The comparison shows that after cross-multiplication their counts agree for the current precision and differ at the next bit. The two multipliers are odd, so exactly one count is zero at the next precision. Keep the current representative if that count passes. Otherwise add the new bit.

[ChooseBit](ChooseBit.lean) proves this rule. [FirstExit](FirstExit.lean) proves that every other passing multiplier in the class is congruent to the chosen one. The chosen value is the least, and later steps cannot decrease it. This makes the first crossing of $L/q$ an exact stopping point **for the low bits and size condition in this class**.

There are at most $2k-q+1$ steps. At the end, if the least solution fits, the comparison and size bound leave just one row. The power-of-two test remains necessary. [OneChoice](OneChoice.lean) gives the exact equivalence, including the cases $5,7,11$. [TwoRoutes](TwoRoutes.lean) combines this address with the earlier possible exceptional row outside L.

## 5. Checking the answer without trusting the search

A certificate records a failed step $j+1$ and its multiplier $x$. A single count check establishes that $x$ is a valid representative of the required width. Its preceding value is $x$ reduced modulo $2^{d_0+j}$. Verify that the preceding value fits and $x$ does not. [ExitWitness](ExitWitness.lean) proves that this identifies the first exit.

The count can have far more digits than we need. For a requested divisor $p$, work modulo $m=k!p$. Maintain the current coefficient and partial sum multiplied by $i!$. Starting with $(1,1)$ modulo $m$, update

$$a=(n-i)c\bmod m,\qquad (c,s)\ \longleftarrow\ (a,((i+1)s+a)\bmod m).$$

Use natural subtraction at $i>n$. At that point the coefficient has vanished. At the end $s=0$ iff $p\mid S_k(n)$, since $k!$ is positive and the modulus carries the same factor. [CompactCount](CompactCount.lean) proves this for every natural $n,k,p$.

The Python search can skip several bits at a time, but its guesses must pass the proved check. [RecordBatch](RecordBatch.lean) and [FirstBand](FirstBand.lean) assemble the verified results. For every odd $5\le k\le1{,}023$, all later hits have $n+1\mid L/2$.

## Unresolved

We have removed the full power of two from the divisor list through 1,023 swaps. The remaining rows and the possibility of larger exceptions are open in general. The total number of surviving rows need not halve when the divisor bound halves.
