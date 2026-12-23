# The gap after halfway

[Reader](index.html) · [Guide](README.md) · [Lean map](MAP.md)

## 1. Why a second hit leaves evidence in the middle

Write $S_k(n)=\sum_{i=0}^k\binom ni$. A warning needs an extra bit exactly when $n>k$ and $S_k(n)=2^b$ for some natural $b$. We assume $k>0$ throughout. At $n=2k+1$, complementing a subset pairs each legal answer with a violation. This gives the first hit. The earlier **lower_half** and **halfway** theorems cover this step.

For any proposed later hit put $a=k+1$ and write $n=2a+d$ with $d\ge0$. The legal subsets and their complements leave precisely the middle block

$$U=\sum_{i=0}^{d}\binom n{a+i} = 2^n - 2S_k(n).$$

If the legal count equals $2^b$, then $2^{b+1}$ divides $U$. The block is positive. Our objective is to show that the central coefficients cannot supply that much divisibility when $d\le a$. In terms of runs, this is $n\le3(k+1)$.

## 2. A small common multiple

For every $t\ge0$ there exists a positive integer $B_t$ divisible by every $\binom ti$ and satisfying

$$(t+1)B_t\le4^t.$$

Take $B_0=1$. For $t>0$ put $h=\lfloor t/2\rfloor$ and $B_t=\binom th B_h$. For $i\le h$ the identity

$$\binom th\binom hi =\binom ti\binom{t-i}{h-i}$$

gives the divisibility, and symmetry handles the rest. The two terms at $h$ and $h+1$ in row $t$ have sum $\binom{t+1}{h+1}\le2^t$. Hence

$$(t+1)B_t=\binom{t+1}{h+1}(h+1)B_h\le2^t4^h\le4^t.$$

This argument is proved in [CommonRow](CommonRow.lean).

## 3. Use just half the middle block

Set $t=\lfloor d/2\rfloor$, $B=B_t$, $C=\binom na$, and $M=B\binom{a+t}t$. The crucial exchange for $i\le t$ is

$$\binom n{a+i}\binom{a+t}t\binom ti
=C\binom{a+d}i\binom{a+t}{t-i}.$$

Since $\binom ti\mid B$, it follows that $C\mid M\binom n{a+i}$. Furthermore $a+t\le a+d-i$. This gives

$$\binom{a+d}i\binom{a+t}{t-i}
\le\binom{a+d}i\binom{a+d-i}{t-i}
=\binom{a+d}t\binom ti.$$

Consequently $M\binom n{a+i}\le CB\binom{a+d}t$. For $i>t$, replace $i$ by $d-i$. The corresponding coefficients are equal. Summing the individual identities gives

$$MU=CT,\qquad 0<T\le (d+1)B\binom{a+d}t\le2^{d+1}\binom{a+d}t.$$

The final bound uses $d+1\le2(t+1)$ and Section 2. [HalfBlock](HalfBlock.lean) checks all of these inequalities, including the odd and even lengths through a single floor division.

## 4. Keep the actual power of two

Mathlib's **Nat.factorization_choose_le_log** implies that the power of two dividing $C$ is at most $2^{\lfloor\log_2 n\rfloor}\le n$. The power of two dividing $T$ is at most $T$. Thus if $2^e\mid U$, then $2^e\mid CT$ and

$$2^e\le nT\le n\,2^{d+1}\binom{a+d}t.$$

At a hit we can use $e=b+1$ and cancel a factor of two. We obtain

$$S_k(n)\le n\,2^d\binom{a+d}t.$$

Using the actual power $2^b$ here retains more information than using just the halfway lower bound.

## 5. Move every proposed hit to the same reference row

Assume $d\le a$. Adding one run can at most double the legal count. After $a-d$ more runs we have reached $3a$. Also $3\binom{3a-1}{a-1}=\binom{3a}a$. Together these give

$$\binom{3a}a\le3S_k(3a)
\le3\,2^{a-d}S_k(n)
\le9a\,2^a\binom{2a}t.$$

The factor $2^{a-d}$ exactly cancels the dependence on $d$ in $2^d$, leaving $2^a$. All the possible later positions now face one [ratio test](Ratio.lean) with $2t\le a$.

## 6. Why this cannot happen for large allowances

One term in $(1+3)^{2a}$ gives $3^{2a-t}\binom{2a}t\le4^{2a}$. Squaring and using $2t\le a$ yields

$$27^a\binom{2a}t^2\le256^a.$$

If the ratio test in Section 5 held, squaring it and multiplying by $27^a$ would imply

$$27^a\binom{3a}a^2\le81a^2\,1024^a.$$

[Tilt](Tilt.lean) proves the opposite strict inequality for every $a\ge109$. The initial comparison at $a=109$ uses exact integers. To propagate it, write $R_a=\binom{3a}a$. The factorial identity gives

$$(2a+1)(2a+2)R_{a+1}=3(3a+1)(3a+2)R_a.$$

For $a\ge109$, $2R_{a+1}\ge13R_a$ and $4\cdot1024(a+1)^2\le13^2\cdot27a^2$. Thus the strict comparison survives one more step. This proves the entire large range without an upper bound on either $k$ or $n$.

## 7. The finite boundary and the first proof

For $a<109$, [AfterHalfway](AfterHalfway.lean) checks all rows with $a<3d$ and $d\le a$ using the previously verified binomial recurrence. It deliberately splits the work into small groups.

For $3d\le a$ the proof reuses [the first, narrower result](UniformGap.lean). Here is its independent estimate. Use Section 3 without reflection, replacing $t$ by $d$ and bounding the two binomial factors by $\binom{a+2d}d\binom di$. This gives $T\le4^d\binom{a+2d}d$. The legal count at a later hit is strictly larger than at halfway, so $2^{2a}\mid U$. One term of $(1+4)^{a+2d}$ and $5^3<2\cdot4^3$ give $\binom{a+2d}d^3\le2^{a+8d}$. Thus $T^9\le2^{3a+42d}\le2^{17a}$. For $a\ge72$ we have $n^9\le(3a)^9<2^a$. Hence $(nT)^9<2^{18a}$, contradicting $2^{2a}\le nT$. The remaining cases at $a<72$ are checked directly. [ShortMiddle](ShortMiddle.lean) gives the integer details.

## 8. What is sharp

There is no later hit with $d\le a$. Hence every later hit must have $n\ge3k+4$. Subtracting the first hit $2k+1$ gives a minimum distance $k+3$. At $k=1$ the first hit is 3 and the second is 7. Their distance is four. [Sharp](Sharp.lean) establishes the precise equivalence that a bound of the form $k+c$ works for every positive allowance exactly when $c\le3$.

This optimality fixes the slope of the distance bound. It does not rule out a stronger statement for large $k$ or for any particular family.
