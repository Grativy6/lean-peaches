# When does a warning require another bit?

[Experiment](../README.md) · [Proof map](../MAP.md)

Let $M(n,k)=\sum_{j=0}^k \binom nj$, with coefficients beyond the row taken as zero. The previous [price law](KSwaps.lean) implies that a paid warning is equivalent to

$$
k<n \qquad\text{and}\qquad M(n,k)=2^b
$$

for some integer $b\ge0$. The extra outcome is needed only if a violation is possible. Empty-set and one-swap counts are $1$ and $n+1$ respectively. This proves the first two rows of the table in the guide.

## A line we cannot cross

Put $j=n-1-k$. Complementing subsets gives $M(n,j)+M(n,k)=2^n$. At $j=k$ these two terms are equal. For $j<k<n$, strict growth in the limit puts $M(n,k)$ strictly between $2^{n-1}$ and $2^n$. That interval contains no power of two. This proves both the halfway family and the exclusion above it.

## Two swaps, without a search ceiling

For $n>2$ the count satisfies

$$
2M(n,2)=n(n+1)+2.
$$

If the count is $2^b$, then $(2n+1)^2+7=2^{b+3}$. This is the [Ramanujan–Nagell equation](https://www.renyi.hu/~gharcos/ramanujan_nagell.pdf). The following argument proves the required bound directly in [Seven.lean](Seven.lean). No general theorem about that equation is imported.

Write $e=b+1$. If $e$ is even, $(2n+1)^2+7$ is a square, yet it lies strictly between the squares of $2n+1$ and $2n+2$ for $n\ge3$. So $e$ is odd.

### Turn a possible solution into a recurrence

Use ordered integer pairs for $a+c t$ with $t^2=t-2$. Multiplication by $t$ sends $(a,c)$ to $(-2c,a+c)$. The quantity $N(a,c)=a(a+c)+2c^2$ doubles under this step. Start at $(1,0)$ and write $(A_e,B_e)$ for the result after $e$ steps.

Take $a=n$ when $n$ is even and $a=-n-1$ otherwise. Then $(a,1)$ has odd coordinate sum and $N(a,1)=2^e$. Every pair with odd sum and this norm equals $(A_e,B_e)$ up to an overall sign. Here is the descent.

- At norm one, $(2a+c)^2+7c^2=4$ forces $c=0$ and $a=\pm1$.
- At even norm, odd $a+c$ forces $a$ even. Put $j=a/2$. The previous pair is $(c+j,-j)$. Its sum $c$ is odd and its norm is half as large. Multiplication by $t$ gives back $(a,c)$.

Hence $B_e=\pm1$. For odd $e\ge3$ the pair is $(2,3)$ modulo 4, starting at step 3 and advancing two steps at a time. That leaves $B_e=-1$.

### Why the recurrence cannot return to −1 after step 13

The pairs at steps 3, 5 and 13 are $(-2,-1)$, $(6,-1)$ and $(-90,-1)$. These indices represent all three residues modulo three.

The key lemma in the source is **gap**. For every positive $m$ one can write

$$
t^{3m}=1+u(p+qt),\qquad u\ne0,\quad p\equiv3q\pmod7,\quad q\not\equiv0\pmod7.
$$

For $7\nmid m$, take $u=1$. Multiplying by $t^3=-2-t$ shows by induction that $A_{3m}-1\equiv3B_{3m}$ and $B_{3m}\equiv-m$ modulo seven.

For $7\mid m$, apply the lemma first at $m/7$. Write $Z=p+qt$ and $p=3q+7r$. Both coordinates of $Z^2$ are divisible by seven. In $(1+uZ)^7$, all terms after $1+7uZ$ are therefore multiples of $49u$, including the seventh power. Factor out $7u$ in the new difference. The new $p,q$ agree with the old ones modulo seven. The explicit polynomial witnesses in **lift_seven** let Lean check the expansion using integer arithmetic.

For an index $e>13$, choose the earlier seed $(x,-1)$ in its residue class. The difference in indices is $3m$ with $m>0$. Multiplying by the display above changes the second coordinate by

$$
u\big((x-1)q-p\big).
$$

For this difference to vanish, $(x-4)q$ would have to vanish modulo seven. None of $-2,6,-90$ equals 4 modulo seven, and $q$ is nonzero there. This is impossible.

Thus $e\le13$. The elementary equation forces $n\le90$. The final finite check in [Warnings.lean](Warnings.lean) gives **5 and 90**, and substitution checks both directions. Only 90 is outside halfway.

## Three swaps, without a search ceiling

Now use

$$
6M(n,3)=(n+1)(n(n-1)+6)=3\cdot2^{b+1}.
$$

Any positive factor of $3\cdot2^e$ that is not divisible by 16 is at most $3\cdot 8=24$. The proof strips twos from the complementary factor while the exponent is at least four.

If $n\ge24$, the first factor is at least 25 and must be divisible by 16. Then $n\equiv15\pmod{16}$, so the second factor is 8 modulo 16. That would put the second factor at most 24, impossible at this size. Therefore $n\le23$, which also gives $b\le11$. The remaining finite check gives **7 and 23**. Only 23 is outside halfway.

## A complete inverse search at any positive width

Fix $b>0$. The zero-limit case has starting width zero. For $k>0$ the recurrence

$$
M(n+1,k)=M(n,k)+M(n,k-1)
$$

makes the count strictly increasing in $n$. If a hit exists, the halfway bound gives $n\ge2k+1$ and hence $2^b\ge M(2k+1,k)=2^{2k}$. Also $n+1\le M(n,k)$ since all single changes fit. Thus every candidate has

$$
1\le k\le\lfloor b/2\rfloor,\qquad 2k+1\le n<2^b.
$$

Search each of those finitely many columns for the last integer $q$ with $M(q,k)\le2^b$. The adjacent integers give a certificate

$$
M(q,k)\le2^b<M(q+1,k).
$$

Only equality on the left can be a hit. For instance, at $b=12$ and $k=3$ the counts are 4,090 at 29 runs and 4,526 at 30. Both sides miss 4,096. Strict growth excludes every other run count in that column.

[Finder.lean](Finder.lean) proves the search complete for arbitrary positive width. [Sweep.lean](Sweep.lean) proves the corresponding scan by run count. These are finite procedures for any given width or horizon. The proof for a fixed starting width and the all-width classification for fixed limits answer different questions.
