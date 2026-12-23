# How the two size comparisons work

[Main argument](ARGUMENT.md) · [Lean map](MAP.md)

Fix $k\ge16$. Use the notation $c=k(\lfloor\log_2 k\rfloor+2)$, $w=c+k$, $F=k! S_k$. We have two hits $x<y$, $u=\lfloor\log_2 x\rfloor$, $v=\lfloor\log_2 y\rfloor$, and the following facts from the preceding argument.

- F has k distinct roots in a characteristic-zero domain. They may come from the binary branches or the algebraic closure. The roots in the algebraic closure serve only for the following degree argument.
- $2^{(k-1)u}\mid y-x$ and $v\ge(k-1)u$.
- $2^{kv-c}\mid F(y)$, and $F(x)\ne0$.

## 1. A general nonzero witness

Let $P_j$ be the coefficient of $T^j$ in $P(X+T)$. We use integer polynomials A and B of degree at most d, each coefficient of absolute value at most $2^H$. Require at least one nonzero and

$$ F\mid A_j(X)+X B_j(X)\qquad(0\le j<m). $$

At every root z of F, the polynomial $A+zB$ vanishes to order at least m at z. The Wronskian

$$ W=A'B-AB'=(A+zB)'B-(A+zB)B' $$

then vanishes there to order at least $m-1$. It has degree at most $2d$.

If $d<(k-1)m$, W is nonzero. Indeed, for $B=0$ the k roots would already force $\deg A\ge km$. Otherwise a zero Wronskian forces A and B to be proportional over the rationals by comparing leading coefficients, cancelling and observing the drop in degree. The scalar multiplying B in $A+zB$ can vanish for at most one z. B would need degree at least $(k-1)m$.

For any $s$ with $2d<k(m-1)+s$, some $r\le s$ gives a nonzero integer

$$ J=(A+yB)_r(x). $$

Otherwise W also vanishes to order at least s at x, distinct from the k roots since $F(x)\ne0$. That exceeds its degree. [Multiplicity](Multiplicity.lean) counts orders by the multiset of roots. [RowZeros](RowZeros.lean) carries out the Wronskian argument.

Expand the r-th Hasse derivative at y. Its Taylor coefficient of order j equals $\binom{j+r}j(A_{j+r}(y)+yB_{j+r}(y))$. When $j+r<m$ it carries the factor $F(y)$. Every later term at x contains $(x-y)^{m-r}$. On the other hand, direct evaluation at x costs a factor of at most $2^d$ for the derivative and another $2^d$ for the number of terms. Therefore

$$ 2^b\mid J,\quad b=\min\{kv-c,(k-1)u(m-r)\}, $$
$$ 0<|J|\le 2^{d(u+3)+H+v+1}. $$

The goal is to make that upper exponent smaller than b.

## 2. Obtaining the pair

A height bound $2^c$ for F follows by induction on the falling product recurrence. Each falling-product step costs a factor of at most $2^{\lfloor\log_2 k\rfloor+1}$. Clearing the count multiplies the previous polynomial by the current index and adds the new falling product, so one more bit per step suffices. [Coefficients](Coefficients.lean) proves the recurrence bounds.

For two lists of $d+1$ coefficients using L bits each, the table of m remainders modulo F has k coefficients per row. Hasse derivation, multiplication by X, addition and at most $d+1$ steps of monic reduction cost at most $(d+1)(c+2)$ bits. Allow two more bits for the signed encoding. Thus

$$ 2L(d+1) > (L+(d+1)(c+2)+2)km $$

suffices for two distinct lists to have identical tables. Their difference gives the pair with $H=L+1$. The earlier box-collision lemma works for arbitrary parameters satisfying this strict inequality.

## 3. Two hits per ending at the earlier threshold

Use $m=32t,\ d=(16k+1)t$ and

$$ H=H_0t,\qquad H_0=(16k+1)((c+2)(16k+2)+2)+1. $$

The earlier spare-room estimate proves the strict list inequality with $L=(H_0-1)t$. The derivative order can be taken at most $2t+k+1$. Suppose $v\ge(k-1)^2u$ and take $t=\lfloor v/(32u)\rfloor$. Then $t\ge7$, $k+1\le3t$ and $v+1\le37tu$. Thus $m-r\ge27t$, and $kv-c\ge27t(k-1)u$ for $u\ge c$. The required strict comparison reduces to

$$ (16k+38)u+3(16k+1)+H_0 < 27(k-1)u. $$

[UniformScale](UniformScale.lean) checks this for every $u\ge U=33kw$. The multiplier 32 fails this precise inequality at k = 16. A third hit would give $v\ge(k-1)^2u$ by two successive jumps, which is now impossible.

## 4. One hit per ending at the later threshold

Write $K=(13k+1)(c+2)+2$ and $V=8K$. Assume $u\ge V$. The following two comparisons separate the ranges according to the ratio of the two floor logarithms. They do not divide by an unknown hit exponent.

### The closer range, $(k-1)u\le v<4ku$

Fix $m=20,\ d=13k,\ L=\lfloor 7K/2\rfloor,\ H=L+1$. The list inequality holds because $6L\ge20K$. These polynomials have fixed size independent of x and y. The improvement is that **W cannot vanish at x**.

For $0\le i\le2d$ the coefficient and evaluation bounds give

$$ |W(i)|\le 2^h,\qquad h=d+2H+2d(\lfloor\log_2 d\rfloor+3)+1. $$

[FixedPair](FixedPair.lean) proves $h+2\le V$ and $2d\le 2^h$. If W is nonconstant, the small-row difference argument from the main proof, applied with degree bound $2d$, gives $|W(x)|>2^h$. A nonzero constant is automatic. Thus $A+yB$ and its derivative cannot both vanish at x. Now $r\le1$, so $m-r\ge19$.

Write $e=13k(u+3)+H+v+1$. [ShortWitness](ShortWitness.lean) shows that $e+1+c\le kv$ using the lower bound on v, and $e+1\le 19(k-1)u$ using the upper bound. The first comparison uses $(k-1)^2\ge13k+3$, and the fixed overhead is covered by $3(13k)+H+1\le u$. This gives the contradiction.

### The distant range, $v\ge4ku$

Return to the scaled pair in Section 3 with one change. Take $t=\lfloor v/(21u)\rfloor$. Then $t\ge3,\ k+1\le7t$ and $v+1\le28tu$. Hence $m-r\ge23t$. The upper exponent e now satisfies

$$ e=(16k+1)t(u+3)+H_0t+v+1,\qquad e+1+tu\le21ktu $$

because $3(16k+1)+H_0 < (5k-30)u$ for $u\ge V$. The bound $c\le tu$ gives $e+1+c\le kv$. Also $21k\le23(k-1)$, so $e+1\le (k-1)u(m-r)$. This covers equality at $v=4ku$. [WideRatio](WideRatio.lean) proves the estimates and [Single](Single.lean) applies them in the two ranges.

## Unresolved

The small nonzero witness compares two late hits in one ending. It gives no contradiction from one isolated late hit in that ending. The earlier threshold, the later threshold and the final cardinality bounds are sufficient guarantees. No optimality claim is made beyond the explicit multiplier test in Section 3.
