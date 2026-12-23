# Why the bell must stop

22 December 2026 · Hearthline for Chris Pang. [Reader](index.html) · [Source map](MAP.md).

## 1. Convert the question to a count

Write $S_k(n)=\sum_{i=0}^k\binom ni$. For labeled runs, the subset itself identifies the legal report. If $k\ge n$ there is no overflow. Otherwise the extra label raises the minimum fixed width precisely when $S_k(n)=2^b$ for some natural b. Call such an n a hit. The formal predicate is `Window.Warning.Extra n k`.

At $n=2k+1$, exactly one of each complementary pair of subsets has size at most k. This gives $2^{2k}$ legal reports and at least one hit for every allowance. At zero every positive row is a hit. At one, all rows $2^b-1$ with $b\ge2$ are hits. The prior two-swap classification gives exactly 5 and 90.

It remains to prove finiteness at every fixed $k\ge3$. Suppose instead that there are arbitrarily late hits. We will find a nonzero integer divisible by a power of two greater than its own absolute value. The two measurements of that integer come from different expansions of the same polynomial.

## 2. What infinitely many hits would force

The cleared count $F(X)=k!S_k(X)$ is a monic integer polynomial of degree k. At every hit $F(n)=k!2^b$. Think of a 2-adic integer as a consistent choice of low binary digits at every precision. The closures of the successively later sets of hits are nonempty, compact and nested. There is a point z in all of them. However many low bits of z we choose, there are arbitrarily late hits matching those bits.

Every positive-degree integer polynomial G dividing F satisfies $G(z)=0$. Indeed, $|G(n)|$ eventually exceeds every fixed bound, while at a hit its odd part divides $k!$. Given any q, sufficiently late hits therefore have $2^q\mid G(n)$. This passes to z at each precision by closedness. This is the content of [Accumulation](Accumulation.lean).

In particular z is integral. Its monic minimal polynomial divides F. Strip it off. Every successive monic quotient of positive degree is still a factor of F, so the same reasoning applies. Thus $F=g^e$ for that one minimal polynomial g. Now

$$F(0)=k!,\qquad F(1)=2k!.$$

Their exponents of two differ by one, and e divides both exponents. Hence $e=1$. In particular $F'(z)\ne0$, since its degree is smaller than k and we are in characteristic zero. [Minimal](Minimal.lean) only needs this conclusion under the assumption of arbitrarily late hits.

Put $c=k(\lfloor\log_2 k\rfloor+2)$. The earlier bound $n^k\le 2^cS_k(n)$ at a hit follows by keeping the last binomial coefficient and using $n\ge 2k+1$. Thus for $u=\lfloor\log_2 n\rfloor$ and $a+c\le ku$, we have $2^a\mid F(n)$.

Choose q large enough that the derivative at z is visible modulo $2^q$. For hits $x\le y$ matching those q low bits, write

$$F(y)-F(x)=(y-x)\bigl(F'(x)+(y-x)w\bigr),\qquad w\in\mathbb Z.$$

The term in parentheses is nonzero modulo $2^q$. With $u=\lfloor\log_2 x\rfloor$ and $C=q+c$, the left side is divisible by $2^{ku-c}$ when u is large. Consequently

$$2^{ku-C}\mid y-x.$$

This slightly relaxed inequality is all [Neighbours](Neighbours.lean) needs.

## 3. Make a bounded polynomial with many cancellations

Let $P_j$ denote the j-th Hasse derivative, the coefficient of $T^j$ in $P(X+T)$. Fix a positive integer t. Put

$$m=32t,\qquad d=(16k+1)t.$$

We seek integer polynomials A and B of degree at most d, at least one nonzero, with

$$F\mid A_j(X)+X B_j(X)\quad (0\le j<m).$$

There is one constant H depending only on F such that the coefficients of both can be bounded by $2^{Ht}$ for every t. Here is the full size calculation.

* Choose h so the coefficients of F have magnitude at most $2^h$. Start with two lists of $d+1$ coefficients chosen in $[0,2^L)$. For any j, forming $A_j+XB_j$ costs at most a factor $2^{d+1}$ in coefficient size by the binomial bound.
* Reduce modulo F by cancelling leading coefficients. Monicity makes each step integral, and each step costs at most a factor $2^{h+1}$. At most $d+1$ steps are needed. Each of the k coefficients in a remainder has magnitude at most $2^s$ with $s=d+1+L+(h+1)(d+1)$. Use $s+2$ bits per signed coefficient.
* The input has $2L(d+1)$ bits. The entire table of remainders uses at most $(s+2)km$ bits. Take $E=(h+2)(16k+2)+2$, $K=(16k+1)E$ and $L=Kt$. Then $s+2\le L+Et$ and
  $$2L(d+1)-(L+Et)km=2Et^2+2L>0.$$
* Two distinct inputs have the same table. Subtract. The differences satisfy all the required divisibilities. Their coefficient magnitudes fit $2^{Ht}$ with $H=K+1$.

The point is that H is fixed **before** choosing either hit. See [Reduction](Reduction.lean), [BoxCollision](BoxCollision.lean) and [Auxiliary](Auxiliary.lean).

## 4. Guarantee a surviving integer

The diagonal conditions make $A(X)+z B(X)$ vanish to order at least m at z. The Wronskian

$$W=A'B-AB'=(A+zB)'B-(A+zB)B'$$

therefore vanishes there to order at least $m-1$. Each power of a zero at z costs a factor of F in an integer polynomial. To see this, divide out F once by minimality and use its simple zero at z to reduce the order by one. Hence $F^{m-1}\mid W$.

Why is W nonzero? If $B=0$, A alone would have a zero of order m, forcing degree at least $km>d$. Otherwise $W=0$ would imply rational proportionality. Two nonzero polynomials with zero Wronskian have equal degrees by comparing leading terms. Cancelling their leading coefficients would preserve zero Wronskian and strictly drop one degree, so the difference after cancellation must be zero. This also covers $A=0$ directly. Because z has degree at least two, $A+zB$ is then a nonzero scalar multiple of B. This would force B to have degree at least km. Both possibilities are impossible.

Let x be a hit. We have $F(x)\ne0$. For any integer y, take $s_0=2t+k+1$. If every Hasse derivative through order $s_0$ of $A+yB$ vanished at x, the same Wronskian would vanish there to order at least $s_0$. Counting this separately from the factor $F^{m-1}$ gives

$$\deg W\ge k(m-1)+s_0=2d+1,\qquad \deg W\le 2d.$$

Thus some $r\le s_0$ gives a **nonzero integer**

$$J=(A+yB)_r(x).$$

[Nonvanishing](Nonvanishing.lean) checks both parts, including the cases where one of the two polynomials vanishes.

## 5. Give the same integer two incompatible sizes

Choose x matching the q bits above with $u=\lfloor\log_2 x\rfloor$ so large that

$$u\ge29C+3(16k+1)+H+1.$$

Then choose another hit $y\ge x$ matching those bits, with $v=\lfloor\log_2 y\rfloor\ge (32+k+1)32u$. Only now choose $t=\lfloor v/(32u)\rfloor$ and construct the polynomials. We have $t\ge32$, $t\ge k+1$, $32tu\le v$ and $v+1\le33tu$. Since $r\le2t+k+1$, we have $m-r\ge29t$.

**Read at y.** Expand $(A+yB)_r$ around y, then evaluate at x. Its j-th Taylor coefficient is

$$\binom{j+r}{j}\bigl(A_{j+r}(y)+yB_{j+r}(y)\bigr).$$

For $j+r<m$ this contains the factor $F(y)$. All later terms contain $(x-y)^{m-r}$. The first group is divisible by $2^{29t(ku-C)}$ because $29t(ku-C)+c\le kv$. The second group carries the same divisor by the shared binary ending. [Divisibility](Divisibility.lean) handles this split exactly.

**Read at x.** Before evaluation the coefficients have size at most $2^d(1+y)2^{Ht}$. Summing powers at x costs at most a further $2^d x^d$, using $d+1\le2^d$. Hence

$$0<|J|\le2^{d(u+3)+Ht+v+1}.$$

That exponent is at most $(16k+34)tu+(3(16k+1)+H)t$. It is strictly below $29t(ku-C)$ since $13k-34\ge5$ and u pays the fixed overhead. A nonzero multiple of a positive integer cannot have smaller magnitude. This is the contradiction in [Bill](Bill.lean) and [TwoHits](TwoHits.lean).

[LastHit](LastHit.lean) concludes that each fixed $k\ge2$ has only finitely many hits. The halfway hit guarantees a greatest one. The two-hit argument used a point supplied by a hypothetical infinite set and the freedom to choose the second hit arbitrarily far beyond the first. It gives no general numerical upper bound on a lone very late hit.

## 6. What would a receiver need to remember?

Let N be that last hit. A start $x\le N$ has a final bell at offset $N-x$. Distinct starts through N therefore give distinct schedules, and all later starts give the same silence.

Suppose the public record consists of the b low bits of each legal count from the starting row onward. For positive k and b, equality of two such recordings means equality of starting rows modulo $D=2^{\lfloor\log_2 k\rfloor+b}$, by the earlier exact period theorem. At zero visible bits take D = 1. The earlier window theorem shows that k successive readings already determine the entire record.

The starts $0,D,\ldots,\lfloor N/D\rfloor D$ share one recording and have different final bells. Add one more multiple of D for silence. This forces at least $\lfloor N/D\rfloor+2$ private states. For the converse, while $x\le N$, save $\lfloor x/D\rfloor$. With the public phase this recovers x. After N reserve one code for silence. This works for every phase. [MemoryPrice](MemoryPrice.lean) proves optimality even for an unrestricted decoder.

Exactly one private bit suffices when $D>N$. At two swaps, $N=90$ and the first such public precision is six. At three, $N=23$ and it is four. The earlier fourteen-swap result gives $N=29$, so the transition there is from one visible bit to two. At any finite precision a later repeat still defeats the public recording alone.

At zero swaps it suffices to record whether the start is zero. At one swap any two distinct starts have different signals. Advance the smaller start to a sufficiently large hit $2^i-1$ so the larger start falls strictly before the next hit. Every periodic public phase therefore conceals infinitely many distinct schedules. [EdgeCases](EdgeCases.lean) gives the exact finite-memory threshold for fixed public precision. Only one swap needs infinitely many private states.

## Unresolved

An explicit final-row bound, or a proof that no extra hit exists for any k from four onward, would settle more. Neither follows merely by knowing every individual list ends.
