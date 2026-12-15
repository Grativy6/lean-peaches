# The price of one more link alternates

[Main result](README.md) · [Root and normalization](root.md) · Numerical controls

Let $A_n$ be the greatest number of distinct updates hidden by one old report on $n$ links. The number of extra bits is $\lceil\log_2 A_n\rceil$. The following limits concern the counts before rounding.

$$
 \lim_{j\to\infty}\frac{A_{2j+1}}{A_{2j}}=4,\qquad
 \lim_{j\to\infty}\frac{A_{2j+2}}{A_{2j+1}}=R^2/4\approx4.079596.
$$

## Why the end factors become exact

In [the notation of the proof](root.md), $G=U^2PD^2$, $M=G/R^2$ and $v$ is the unit eigenvector with $vM=v$. On vectors with zero initial coordinate the quadratic form of $G$ is bounded by 16 times the squared norm. The remaining diagonal bands $1,4,6,4,1$ have row sums at most 16.

For any $z\perp v$, choose $t$ so that $z+tv$ has zero initial coordinate. Its quadratic form is
$$
 \langle zG,z\rangle+t^2R^2\le16(\|z\|^2+t^2).
$$
Since $R>4$, the orthogonal complement has quadratic form bound 16 as well. The operator is positive and symmetric. Cauchy for its nonnegative quadratic form, obtained by testing $x+ty$ for every real $t$, gives the corresponding norm bound. Thus on that complement $M$ contracts by at most $16/R^2<1$.

The normalized value for $C(p,q,k)$ is $\langle x_p M^k,x_q\rangle$. It approaches $\alpha_p\alpha_q$, with error at most
$$
 (16/R^2)^k\|x_p-\alpha_p v\|\,\|x_q-\alpha_q v\|.
$$
The end choices are $2,2$ for even $n$ and $1,2$ or $2,1$ for odd $n$ once $n\ge15$.

## Why one of the two limits is exactly four

Put $t=-rs$ and $y=r+s$, using the two decaying roots at $R$. Their equations give $y=4t/(1-t)$. The recurrence for $u_j=(r^{j+1}-s^{j+1})/(r-s)$ extends backwards with $u_{-1}=0,\ u_{-2}=1/t$. At zero the bulk recurrence and the actual boundary equation agree, so
$$
 R^2=1/t+6+4y+u_2=10+8y+2u_2,\qquad u_2=y^2+t.
$$
Hence $1/t=(2+y)^2+t$, $R^2=2+2/t$, and $y(R^2-4)=8$. The same equations give $t^3+t^2+7t-1=0$, or $X^3-20X^2+64X-64=0$ for $X=R^2$.

Using the two starting rows in [the norm calculation](root.md),
$$
 \frac{\alpha_1}{\alpha_2}
 =R\,\frac{4+2y}{14+10y+2u_2}
 =R\,\frac{4+2y}{R^2+4+2y}
 =\frac4R.
$$
Each extra link contributes another factor $R$ to the unnormalized score. The end factor changes by $\alpha_1/\alpha_2$ or its reciprocal. This yields the two limits and the asymptotic information per link $\log_2 R$. The limiting factors do not claim exact multiplication on a finite chain.
