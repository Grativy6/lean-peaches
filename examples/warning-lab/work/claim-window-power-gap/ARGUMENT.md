# From signed rounding errors to an exponent above two

[Summary](README.md) · [Experiments](index.html) · [Proof map](MAP.md)

## 1. The quantity to bound

Let $S_k(n)=\sum_{i=0}^k\binom ni$ and $C_0=\binom nk$. A hit requires $n>k$ and $S_k(n)=2^b$. Assume $k>0$ and $n\ne 2k+1$. The earlier linear bound gives $n>3(k+1)$. The earlier quadratic proof gives $k^2<256 n$ when $n\ge2^{511}$ or $k\ge2^{279}$.

Our new argument works by contradiction on a band of allowances. Fix $s\ge0$ and put

$$ A=2^s,\qquad W=2^{s+8},\qquad W^{1024}\le k<(2W)^{1024}. $$

Assume $n<(Ak)^2$. Write $L=\lfloor\log_2 n\rfloor+1$. The band hypotheses give $512\le L\le W^3$. Indeed $2W\le W^2$ gives $n<W^{4098}$ and $4098(s+8)\le W^3$. Our aim is to price the prime factors of $C_0$ and show the coefficient has to be smaller than it actually is.

For every prime $p>k$ dividing $C_0$, let $j=\lfloor n/p\rfloor$ and $r=n-jp$. The earlier Lucas argument gives $r<k$ and $S_k(n)\equiv 2^r\bmod p$. If the proposed exponent b works, the order d of two modulo p divides both $p-1$ and $n-b-j$. The latter is positive since $b+\lfloor n/k\rfloor<n$. The proof takes these conditions from the earlier prime study. For the main contradiction the prime readings and this bound on b already suffice.

Separate the primes at

$$ P=k\lfloor L/256\rfloor,\quad h=6s+46,\quad Q=P2^h,\quad X=\lfloor n/Q\rfloor,\quad Y=\lfloor n/P\rfloor+1. $$

The middle primes $P<p\le Q$ have $X\le j<Y$ and satisfy

$$ \frac{n-k}{j}<p\le\frac{n}{j}. $$

We need their number to be at most $k/3$. The key change is to estimate all of these intervals together.

## 2. Rounding at the two ends

For a positive integer m, the number of multiples of m in the interval for j is

$$
\left\lfloor\frac n{mj}\right\rfloor-
\left\lfloor\frac{n-k}{mj}\right\rfloor.
$$

Subtract the predicted length $k/(mj)$. Twice the signed error is $f_{n-k}(j)-f_n(j)$ where

$$ f_N(j)=2\left\{\frac N{mj}\right\}-1. $$

The braces mean fractional part. At an exact integer the value is −1. This convention matters. If $z=W^{45}$ and $E=W^{94}$, we prove for $N=n$ and $N=n-k$ that

$$ E\left|\sum_{X\le j<Y}f_N(j)\right|\le k\qquad (1\le m\le z^2). $$

It follows that the total error for m is at most $k/E$ in absolute value. The bound concerns the signed total. The sum of the absolute errors can be much larger. [Rounding](Rounding.lean) · [Pooled](Pooled.lean).

For example, with $k=60$, $m=137$ and $1\le j\le5$, the five length predictions add up to $(60+30+20+15+12)/137=1$. At $n=959$ the sum is exact. At $n=8220$ all five tests count the same endpoint. At $n=8280$ that endpoint has just left the window. These examples show why a general argument must account for alignments.

## 3. A block whose slope is near a fraction

Write $B=W^{328}$. At each start x a pigeonhole argument on the $B+1$ multiples of $N/(mx^2)$ gives coprime integers a, q with $1\le q\le B$ and

$$ \left|q\frac N{mx^2}-a\right|\le\frac1B. $$

Suppose $B^3N\le mx^3$. For $0\le t<q$ the exact expansion is

$$
q\frac N{m(x+t)}+at-q\frac N{mx}
=t\left(a-q\frac N{mx^2}\right)
 +\frac{qNt^2}{mx^2(x+t)}.
$$

The first term has magnitude at most one. The second lies between zero and one. Thus the left side is within two of zero. [GridSlope](GridSlope.lean) · [OneBlock](OneBlock.lean).

Taking fractional parts directly across an integer boundary can spoil a small-error argument. Instead put

$$ u_t=\left\{\frac N{m(x+t)}\right\},\quad v_t=q\left\lfloor\frac N{m(x+t)}\right\rfloor+at,\quad Z=q\frac N{mx}. $$

Then $|q u_t+v_t-Z|\le2$. The q integers $v_t$ are distinct even modulo q because a and q are coprime. Both families $Z+2-v_t$ and $v_t+q+2-Z$ consist of q nonnegative values spaced by at least one. Each family therefore has sum at least $q(q-1)/2$. Combining these bounds with the approximation and dividing by q gives

$$ \left|\sum_{t=0}^{q-1}(2u_t-1)\right|\le9. $$

[Separated](Separated.lean) proves this estimate independently of how the integer parts were obtained. In the [rounding experiment](index.html#grid) take $N=q^3$, $m=1$, $x=q^2$, $a=1$ and $B=q$. Both the approximation and the curvature test hold exactly.

## 4. How often can a short period interfere?

Set $T=W^{99}$ and $V=W^{126}$. Call a start exceptional if the approximation holds with any $1\le q<T$. At such a start advance just one step. Otherwise use the q-step block above. At the end allow a tail shorter than B. With R exceptional starts in the whole interval, the resulting inequality is

$$ T\left|\sum_{X\le j<Y} f_N(j)\right|\le9Y+T(R+B). $$

To count R, the scale inequalities ensure $mY^2<BN$ and $TN\le V m X^2$. Thus every exceptional numerator has $1\le a\le V$. If $x\le y$ both work with the same q and a, then

$$
B a (y^2-x^2)\le x^2+y^2,\qquad B(y-x)\le 2Y.
$$

For each pair there are at most $\lfloor2Y/B\rfloor+1$ such integer starts. Consequently $R\le TV(\lfloor2Y/B\rfloor+1)$. [Sweep](Sweep.lean) · [RareStarts](RareStarts.lean).

### Check the actual scales

The [frame calculation](RowsAtScale.lean) gives $k\le W^{11}X$ and $Y\le W^3k$. The first inequality uses $k^2<256n$ and $Q\le W^9 k$. For both endpoints N,

$$ k^2\le512N,\qquad N\le W^2 k^2,\qquad m\le W^{90}. $$

These are enough for all three tests in [Powers](Powers.lean).

- For curvature, $W^{33}B^3N\le W^{1019}k^2\le k^3\le W^{33}X^3$.
- For the smaller slope, $mY^2\le W^{96}k^2\le W^{98}N<BN$.
- For the larger slope, $TN\le W^{123}X^2\le VmX^2$.

The charge is at most $13W^3k$. In detail, $T^2V=W^{324}$, so $T^2V\lfloor2Y/B\rfloor\le2k$, $T^2V\le k$ and $TB=W^{427}\le k$. Thus $E(9Y+T(R+B))\le13W^{97}k\le Tk$. This pays for the signed bound in Section 2.

## 5. The interval sieve gets one error payment

We use the rational weights from the previous chapter. For $1\le a\le z$ let

$$
w(a)=\sum_{\substack{i\le z\\ a\mid i}}\frac{\mu(i)\mu(i/a)}{i},
\quad F(x)=\sum_{\substack{a\le z\\a\mid x}}a w(a),
\quad M=\sum_{i=1}^z\frac{\mu(i)^2}{i}.
$$

Here $\mu$ is the Möbius function. Every prime above z has $F(p)=M$. Expanding $F^2$ couples divisors a and c at modulus $\operatorname{lcm}(a,c)\le z^2$. By Section 2 the total error in the number of multiples for each coupled term is at most $k/E$. Therefore

$$
\sum_{X\le j<Y}\ \sum_{(n-k)/j<x\le n/j} F(x)^2
\le M\sum_{X\le j<Y} k/j+\frac{k}{E}\left(\sum_{a\le z}|a w(a)|\right)^2.
$$

For the main term the earlier diagonal identity gives $\sum_{a,c}w(a)w(c)\gcd(a,c)\le M$. The new payment uses the bound $\sum |a w(a)|\le z(45(s+8)+1)\le W^{47}$. Its square is at most E.

The lower price improves too. Each dyadic block of reciprocals contributes at least $2/3$ by pairing opposite terms. The sum of reciprocal squares is at most $5/3$, by checking five terms and telescoping the rest. Write every positive integer as a square times a squarefree integer. The sum of reciprocals through z is at most $(5/3)M$. Thus $M\ge(2/5)\log_2 z=18(s+8)=3(h+2)$.

Every middle prime is larger than z and belongs to its quotient interval. The intervals may also include composites, whose squares are nonnegative. The harmonic sum of the lengths is at most $(h+1)k$ since $Y\le 2^{h+1}X$. For U middle primes, $UM^2\le M(h+1)k+k$, so $3U\le k$. [StrongerMass](StrongerMass.lean) · [PriceTag](PriceTag.lean) · [SieveCost](SieveCost.lean) · [MiddlePrice](MiddlePrice.lean).

## 6. The other primes and the contradiction

The earlier prime arguments use the count of divisors of $n-b-j$ to bound the number of long periods above Q. Here the allowance A grows with k. To keep the factor-pair proof valid, use the larger length parameter $2^{29}A^4L$ inside that divisor estimate only. Since $h=6s+46$, the required inequality $128\cdot2^{29}A^4 L\lfloor n/Q\rfloor\le k$ follows from $Lk\le512P$. The [last band](FinalBand.lean) then gives at most $41k/512$ such prime factors. The short periods have a product with binary logarithm at most $D(D+1)/2\le k$, where $D=4L^2 T_0$ and $T_0^5\le29^5 n$ bounds the relevant divisor counts via $T_0$. The [size proof](Unsustainable.lean) verifies this with the actual band bounds.

Each full prime power dividing $C_0$ is at most n. For p above $k/128$ its exponent is at most two since $128^3 n\le k^3$. For the small primes we may pay $n^{\lfloor k/128\rfloor}$ for the repeats and square the primorial bound. The middle primes and the long-period primes above Q can each be charged once at their full prime-power cost. This saves the earlier second charge for those groups.

There is therefore an integer e with $C_0\le 2^e$ and

$$
e\le L\lfloor k/128\rfloor+4P+Lk/3+2k+41Lk/512
\le (229/512)Lk.
$$

In the other direction the earlier quarter-scale estimate gives $n\ge k\,2^{\lfloor29L/64\rfloor+3}$ from $k^2<256n$ and $L\ge512$. Then $C_0\ge\lfloor n/k\rfloor^k$ requires $e\ge(\lfloor29L/64\rfloor+3)k>(232/512)Lk$. The two prices are incompatible. See [ChargeOnce](ChargeOnce.lean) and [Unsustainable](Unsustainable.lean).

## 7. Translate back to every allowance

Any $k\ge 2^{8192}$ is in a band $W^{1024}\le k<(2W)^{1024}$ for $W=2^{s+8}$. The contradiction rules out $n<(2^s k)^2$ for every later hit in that band. At larger k the band index only increases. Hence $k\ge2^{1024(s+8)}$ suffices to exclude every later hit strictly below $4^sk^2$.

Also $k<2^{1024(s+9)}$. Multiplying that bound by $k^{1024}$ gives

$$ k^{1025}<(2^{18}n)^{512}. $$

Below the first band, use $k<2^{8192}$ with the earlier $k^2<2^{46}n$, or $k^2<2^8n$ where applicable. These give the exponents 62 and 24. The [power law](PowerLaw.lean) and [finite window](TestWindow.lean) return to the original width predicate and ordinary binomial counts.

No optimality of the constants is assumed. The remaining interval above these bounds still needs an independent classification argument.
