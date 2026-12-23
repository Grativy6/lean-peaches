# How many hits could still be out there?

[Study](README.md) · [Estimates](ESTIMATES.md) · [Proof map](MAP.md)

## 1. Count the labels

The legal answers are the subsets of up to k changes. Write

$$ S_k(n)=\sum_{j=0}^k\binom nj,\qquad F(X)=k! S_k(X). $$

F is a monic integer polynomial of degree k. At $n\le k$ there is no possible overflow. At $n>k$, adding a single label raises the minimum fixed width precisely when $S_k(n)=2^b$ for some b. These are the hits. [Totals](Totals.lean) identifies this formulation with the original warning predicate.

Put $c=k(\lfloor\log_2 k\rfloor+2)$ and $u=\lfloor\log_2 n\rfloor$. A hit satisfies $n\ge2k+1$. The earlier growth bound $n^k\le 2^c S_k(n)$ follows by keeping just the last binomial term and bounding $k!\le k^k$. Thus on a hit at least $ku-c$ low digits of both $S_k(n)$ and $F(n)$ are zero, whenever $ku\ge c$.

We count hits for fixed $k\ge16$. A key ingredient is a **separation statement**. If two very late hits $x<y$ have a sufficiently long common binary ending, their gap is divisible by

$$ 2^{(k-1)u}, \qquad u=\lfloor\log_2 x\rfloor. $$

Consequently $v=\lfloor\log_2 y\rfloor\ge(k-1)u$. In the usual order, the rows are far apart. Measured from the low binary digits they are extremely close. The proof uses both facts.

## 2. Where do the endings and roots come from?

The size argument in Section 4 needs k distinct roots of F in one characteristic-zero domain. It also needs the gap above. We proved two ways to earn those requirements.

### The explicit branches on the screen

A branch consists of a residue r modulo $2^{\lfloor\log_2 k\rfloor+a}$ and an initial demand of w zero bits on the count. On a verified stable branch, requiring another j zero output bits determines exactly j more input bits within that branch. The earlier stable-slope theorem gives both directions. Thus for two hits on that branch, if $w+c\le u$, take $j=(k-1)u$ to obtain the required gap. See [SameEnding](SameEnding.lean).

On each branch we can request any finite number of zeros. Compactness of the 2-adic integers gives an actual root of F with that starting residue. Distinct incompatible residues give distinct roots. This requires no assumption of infinitely many hits. The representative at each precision solves a divisibility problem, and may have many odd factors in its full count. See [BranchRoots](BranchRoots.lean).

For 16, 18 and 20, the finite branch search supplies exactly k disjoint starting classes that cover all hits. [Names](Names.lean) proves the four- and eight-bit distinctions in the table. For sixteen the classes are simply residues modulo 16. Reserve label 16 for the halfway hit 33. If any other hit exists, label it by its residue. The resulting function into seventeen labels is injective on the actual set of hits.

### Without a branch table

A stable search could yield fewer than k classes. The general proof uses the k distinct algebraic roots that **one sufficiently late hit itself forces**. Here is why.

Put

$$ w=c+k,\quad p=3w+4,\quad Q=2kp,\quad T=Q+2w+2. $$

For $0\le i\le2k$, the magnitudes of $F(i)$, $F'(i)$ and every integer polynomial factor of F at i are bounded by $2^{2w}$. Indeed, the falling factorial recurrence puts each coefficient of F within $2^c$. Differentiation costs at most another factor $2^k$. Evaluation at these arguments costs at most $2^w$. A factor takes a divisor of the nonzero integer $F(i)$.

Suppose x is a hit with $u\ge T$. Let G be any nonconstant integer polynomial factor of F. For every $i=0,\ldots,k$ the difference $x-i$ divides $G(x)-G(i)$. If $|G(x)|\le2^{Q+2w}$, every such difference of values has magnitude less than $x-i$. All would vanish. The polynomial $G(X)-G(x)$ of degree at most k would vanish at k + 1 distinct points, forcing G to be constant. Hence $|G(x)|>2^{Q+2w}$. Since $G(x)$ divides $k!2^b$ and $k!\le2^w$, it follows that

$$2^Q\mid G(x).$$

This step avoids any assumed height bound for factors. See [SmallRows](SmallRows.lean) and [AtDepth](AtDepth.lean).

## 3. A small integer combination from two colliding lists

Let G be a prime polynomial and H a polynomial of positive degree with $G\nmid H$. Both degrees are at most k and both obey the sample bound $2^{2w}$. We construct a certificate

$$AG+BH=C,\quad C\in\mathbb Z,\qquad 0<|C|<2^Q.$$

Let $g=\deg G,\ h=\deg H,\ L=p(2k-1)+1$. Choose A of degree less than h and B of degree less than g using coefficient lists with entries in $[0,2^L)$. For $P=AG+BH$ record only the $g+h-1$ differences $P(i)-P(0)$ for $1\le i<g+h$.

Each value has magnitude at most $2^{L+3w+1}$, and each difference needs at most $L+3w+4=L+p$ bits including its sign. The inputs have $L(g+h)$ bits. The outputs have at most $(L+p)(g+h-1)$, strictly fewer since $L>p(g+h-1)$. Two distinct input lists collide. Subtract them. The resulting P takes the same value at g + h points, and has degree less than g + h, so it is constant.

The constant cannot be zero. Otherwise G divides BH and hence B. Its degree bound forces B to vanish and then A to vanish as well, contradicting that the lists differed. Its magnitude is at most $2^{L+3w+2}=2^{Q-1}$. [DifferenceCode](DifferenceCode.lean) and [SmallCertificate](SmallCertificate.lean) implement the argument.

Apply this first to a monic prime factor G of F and to any positive-degree factor H. Both values at x are multiples of $2^Q$. If G did not divide H, the small constant would give a contradiction. Hence G divides every nonconstant factor. Repeatedly removing G shows $F=G^e$. But $F(1)=2F(0)=2k!$. The exponents of two differ by one and are both multiples of e. Thus $e=1$. In particular **F is prime in the integer polynomial ring**, conditional on the late hit.

Now take $G=F,\ H=F'$. The derivative has strictly lower degree, so the same construction gives a nonzero constant. Over an algebraic closure of the rationals this constant is a unit. Consequently F has k distinct roots there. At x the certificate also gives $2^Q\nmid F'(x)$. [ForcedPrime](ForcedPrime.lean) and [UnconditionalRoots](UnconditionalRoots.lean) check both implications.

For a second hit $y>x$ with the same Q low bits, write

$$F(y)-F(x)=(y-x)\bigl(F'(x)+(y-x)z\bigr),\qquad z\in\mathbb Z.$$

The term in parentheses is nonzero modulo $2^Q$. Both values on the left are divisible by $2^{ku-c}$, and $u\ge Q+c$. Removing the second factor gives the separation statement.

Why at most k endings? Ask for $B=Q(k-1)+\mathrm{penalty}(k)$ zero bits of $S_k$, with penalty zero for even k and $\lfloor\log_2 k\rfloor+(k-3)/2$ for odd k. Every hit with $u\ge T$ meets this request. The earlier binary cover theorem partitions all solutions into at most k classes, each specified by a shortest sufficient low-digit ending. The earlier last-differences theorem says an ending of d digits forcing B zeros obeys $B\le d(k-1)+\mathrm{penalty}(k)$. Therefore each class fixes at least Q digits. [LongSuffix](LongSuffix.lean) performs this reduction. The argument never needs to compute the enormous list of residues modulo $2^Q$.

## 4. Why a class runs out of room

The next two thresholds are explicit floor logarithms of starting rows.

$$ U=33kw,\qquad K=(13k+1)(c+2)+2,\qquad V=8K. $$

The [size comparisons](ESTIMATES.md) prove the following.

- For $u\ge U$, a second hit in the same class must have $v<(k-1)^2u$. But each jump multiplies the floor logarithm by at least $k-1$. Three hits all above the threshold are therefore impossible in one class. The whole tail holds at most 2k. The integer coefficient 33 is sharp for the stated sufficient inequalities. Coefficient 32 already fails at k = 16.
- For $u\ge V$, two hits in the same class are impossible. For $v<4ku$ use a polynomial pair of fixed degree with a nonvanishing Wronskian at x. For $v\ge4ku$ scale the degree with the ratio of the logarithms. Both cases give a nonzero integer divisible by a power of two greater than its own absolute value. At most k hits remain in the entire tail.

The two thresholds do different jobs. For example at sixteen, U = 59,136 and V = 163,872. They are upper bounds on the precision needed by this proof. They are not estimated locations of the next hit.

For a global count without any finite scan, [GlobalCount](GlobalCount.lean) takes $j=\lfloor\log_2\lfloor U/(k-1)\rfloor\rfloor+1$. The earlier band bound covers the prefix and gives

$$\#\text{hits}\le k(c+\mathrm{penalty}(k)+k-1)+k(k-1)j+2k.$$

At sixteen this gives 4,688, so a verified exclusion of the early positions is valuable. [Halved](Halved.lean) turns such a prefix result through $2^V-1$ into at most k + 1 hits in total.

## 5. The three finite checks

| k | V | Excluded every additional hit below | Source |
| ---: | ---: | ---: | --- |
| 16 | 163,872 | 2^1,048,572 | Earlier million-bit proof |
| 18 | 206,816 | 2^1,048,578 | Earlier eighteen-branch proof |
| 20 | 254,752 | 2^262,146 | [DeepTwenty](DeepTwenty.lean) |

At twenty swaps a stable ten-bit census finds 112 positions in a full period of 16,384. They collapse into twenty classes. Every hit must occur among the lifted representatives. Each lifting stage roughly doubles the checked input precision. Eighteen stages per class suffice to cover the last interval in the table.

The 360 positions include repeats. There are 53 saturated positions and five occurrences of row 41. Of the others, 300 fail modulo 131,071. The remaining two fail modulo 127.

| Candidate row | Legal count modulo 131,071 | Legal count modulo 127 | Trailing zeros of full count |
| ---: | ---: | ---: | ---: |
| 3,014,674 | 64 | 37 | 24 |
| 131,085 | 16,384 | 0 | 14 |

The modular test follows from $2^e\bmod(2^d-1)=2^{e\bmod d}$ when $d\ge2$. [NextEven](NextEven.lean) uses the general test with the earlier coverage theorem. The displayed intermediate counts were checked separately against a direct binomial implementation. A second calculation in PARI/GP derived its own initial branches and used a derivative of the cleared polynomial to lift the roots. All 360 full positions agreed with the Lean calculation.

## Unresolved

The covered prefix and the bound on later hits do not tell us whether any later slot is occupied. Recovering a hit's label from its suffix is weaker than computing the hit from that label. The all-row uniqueness question at each of these three allowances remains open here.
