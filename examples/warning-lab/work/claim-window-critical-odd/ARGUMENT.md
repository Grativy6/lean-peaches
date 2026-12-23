# Which rows can lie outside the ordinary divisor list?

[Experiment](index.html) · [Summary](README.md) · [Replay map](MAP.md)

## A false lead that we can calculate by hand

Try fifteen swaps. The odd part of the LCM through fifteen is 45,045. Split it just above its bottom six bits.

$$45{,}045=53+64\cdot703.$$

The partner we are looking for must divide 45,045, leave remainder 53 on division by 64 and be no larger than 703. Also require its quotient into 45,045 to exceed one by an odd multiple of 64. Of eleven possible positions, only 693 works. The quotient is 65, giving row $16\cdot65-1=1{,}039$.

But the exact count in that row has just 17 trailing zeros. A winning power of two this late would need at least 30. [SmallMultipliers](SmallMultipliers.lean) verifies both facts. **A necessary condition can identify a unique candidate and still leave us with no winner.**

## The question and the earlier result

For $n$ labeled runs, let

$$S_k(n)=\sum_{j=0}^{k}\binom nj,\qquad L_k=\operatorname{lcm}(1,\ldots,k).$$

Each of the $S_k(n)$ possible sets of up to $k$ swaps needs its own message. With $n>k$ one more message covers all the other sets. This increases the minimum fixed width exactly when $S_k(n)$ is a power of two. The first hit is $n=2k+1$, with count $4^k$. Monotonicity therefore forces $4^k\mid S_k(n)$ at **every** hit.

The earlier odd-allowance theorem in the pinned inputs gives $n+1\mid4L_k$ for odd $k\ge3$. Unless $k+1$ is a power of two, $n+1\mid L_k$ already. The four is sharp when the halfway row is included. At three swaps even the later row 23 needs it.

We now study the remaining family, writing $q=2^{t+1}$ and $k=q-1$. Since $L_k$ contains exactly $t$ factors of two, a missed divisor must have $n+1=qx$. The question is how many different $x$ can qualify.

## Comparing two rows

Work in the 2-adic integers, where odd denominators are invertible. Let $v_2$ count factors of two for a nonzero integer. Pair adjacent binomial coefficients to obtain

$$S_k(qx-1)=qx W_t(x),\qquad W_t(x)=\sum_{j=0}^{2^t-1}\frac1{2j+1}\prod_{i=1}^{2j}\left(1-\frac{qx}{i}\right).$$

This describes the count for $x>0$. The sum also defines $W_t(0)$, a useful reference. Each denominator $i$ has fewer powers of two than $q$.

Here is the [exact comparison](ParityLaw.lean). For $t\ge1$,

$$W_t(x)-W_t(y)=2^{2t-1}(x-y)z\quad\text{for some odd }z$$

**if and only if** $t=1$ or $x,y$ have the same parity. Equality of the inputs is allowed. For distinct positive inputs, put $A=S_k(qx-1)$ and $B=S_k(qy-1)$. Cancelling the two multipliers gives the reader's integer test

$$v_2(yA-xB)=3t+v_2(x)+v_2(y)+v_2(x-y).$$

### Why the coefficient is odd

The [block induction](BlockResponse.lean) keeps track of how the difference changes with the starting address. A function $f$ has controlled variation here when $2(a-b)$ divides $f(a)-f(b)$. Sums and products preserve the property. So does the average of $f(2a)$ and $f(2a+1)$, since a shift changes each term by a multiple of $4(a-b)$.

For a block of length $2^s$ in the sum, start at index $2^s a$ and start the product fresh just after $2^{s+1}a$. Use numerator $2^u x$ with $u\ge s+1$. The induction retains the difference in the form

$$2^{u+s-2}(x-y)\big(f(a)+2g_{x,y}(a)\big).$$

Both functions have controlled variation. The leading function is independent of the choice of $x,y$. At height zero the difference vanishes. For the step, split into halves. Add the left block to the right block multiplied by the product through the left half. [ProductResponse](ProductResponse.lean) compares those products one factor at a time. The two half-block differences admit the average just described. In combining them the extra cross term has a factor $2^{u-s-1}(x+y)$, with $s$ the new height. This is even when there is one more bit of room or when the input parities match. [ResponseTools](ResponseTools.lean) and the identity named stitch carry that calculation.

At height $t$, take $u=t+1$ and address zero. To find the parity of the common leading term, compare 2 and 0. The earlier paired reciprocal result gives $W_t(0)=2^{2t}$ times an odd unit. The halfway count gives $2^{2t+1}\mid W_t(2)$. Their difference has exactly $2t$ factors of two, so the common leading term is odd. This is [calibrated](Calibrate.lean).

For the converse when $t\ge2$, both reference values $W_t(1)=2^{k-t-1}$ and $W_t(2)$ are divisible by $2^{2t}$. Compare any input with the reference of the same parity. Every value is divisible by $2^{2t}$, one factor too many for the displayed law across opposite parities. At $t=1$ the direct identity $3W_1(x)=8x^2-6x+4$ gives the law for all pairs.

## One place per parity

Assume $t\ge3$. Consider positive $x$ satisfying just two necessary conditions,

$$qx\mid4L_k,\qquad 2^{2k}\mid S_k(qx-1).$$

The divisibility condition excludes $4\mid x$. Cancelling the odd part of the multiplier gives $2^{2k}\mid 2^{t+2}W_t(x)$. For two such inputs of equal parity, the comparison therefore forces

$$x\equiv y\pmod {2^{2k-3t-1}}.$$

Both inputs are smaller than that modulus. Indeed [ShortLCM](ShortLCM.lean) proves $2^{2t+2} L_q<4^k$ by doubling from $q=16$, using $4L_{2m}\le4^m L_m$ for $m\ge5$. Combine this with $qx\le4L_k$. Consequently [equal parity forces equality](SeparationOdd.lean).

The even slot belongs to $x=2$, the halfway row. For any later hit outside $L_k$, only the odd slot remains and $n+1\mid2L_k$. Seven swaps are covered separately by the earlier complete result. This proves [the uniform restriction and uniqueness outside](OutsideLCM.lean) for every odd $k\ge5$.

## Recovering the only possible partner

Compare an odd $x$ with 1. Since $S_k(k)=2^k$, [OddDistance](OddDistance.lean) gives

$$S_k(qx-1)=x\big(2^k+2^{3t}(x-1)z\big),\qquad z\ \text{odd}.$$

To cancel the first term even one bit further, the two terms must have the same depth. Thus $v_2(x-1)=k-3t$. Put $R=2^{k-3t}$ and $P=L_k/2^t$. We need $x\mid P$ and $x=1+Rw$ with $w$ odd and positive.

For $t\ge5$, [LongLCM](LongLCM.lean) gives $2^{5t}L_k<4^k$ and hence $P<R^2$. To see where the gain comes from, use the binomial bridge $L_{2m}\mid\binom{2m}m L_m$ and the inductive bound $(3m+1)\binom{2m}m^2\le16^m$. For $m\ge341$ this saves five bits at each doubling. Starting from 64, the proof reserves nine bits for the first three doublings that guarantee only two bits each.

Split $P=B+RH$ with $0\le B<R$. Then $H<R$. Since $x>R$, its partner $r=P/x$ is at most $H$ and satisfies $r\equiv B\pmod R$. Necessarily $r=B$. The [exact test](Complement.lean) is now short.

* Require $B>0$, $B\mid H$ and $H/B$ odd.
* The only possible multiplier is $x=1+R(H/B)$. Conversely these tests actually give the factorization.
* Check whether the resulting count is a power of two. [OneRival](OneRival.lean) proves the equivalence including this last check.

At 63 swaps, $B=39{,}332{,}467{,}330{,}881$ and $H=65{,}628{,}995{,}799$. The partner is already too large. The same strict inequality holds for every $5\le t\le17$, checked in [two](OutsideTable.lean) [parts](Block17.lean) using a [balanced LCM](BalancedOdd.lean). At 31 swaps, 17 short partner positions all fail. At 15, the false lead above is the only survivor. Together with the seven-swap result, [LaterOdd](LaterOdd.lean) proves the ordinary divisor restriction for every later hit with odd $5\le k<524{,}287$.

## Saving the actual row number

There is a difference between a bound on size and a divisibility rule. The halfway row can fail the $2L_k$ divisibility test, but $2(k+1)\le2L_k$ because $k$ and $k-1$ both divide $L_k$ and $k\ge5$. So $n+1\le2L_k$ holds at **every** hit in this range.

For $k\ge12$, $512L_k\le3\cdot4^k$. Check 12 through 22 and split at $s=\lfloor k/2\rfloor$ using $L_k\mid\binom ks L_{k-s}$. For each further doubling with $s\ge12\cdot2^j$, the central square estimate above and $\binom ks\le2\binom{2s}s$ save at least $1+\lfloor(j+1)/2\rfloor$ bits. Summing over $d$ doublings gives $g(d)=d+\lfloor d^2/4\rfloor$.

[ScalePay](ScalePay.lean) proves the recurrence and $g(2a)=a(a+2)$. [FiveSaved](FiveSaved.lean) handles the smaller allowances and proves, for odd $k\ge5$ and either $d=0$ or $12\cdot2^d\le k$,

$$256\cdot2^{g(d)}(n+1)\le3\cdot4^k,\qquad n<2^{2k-6-g(d)}.$$

The first bound is an equality for $k=5,n=11,d=0$. Row 11 needs four binary digits. A uniform reduction to $2k-7$ digits would fail. No optimality is asserted at each larger scale.

## Unresolved

The ordinary divisor list remains a search space. The exceptional row test above is necessary and sufficient for its two elementary factor conditions. Only the last count can turn it into a hit. Arithmetic examples beyond the Lean table remain separate in the [survey](survey.py).
