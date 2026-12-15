# The repeating block and the cost of leaving it

[Path notation](finite.md) · [Terminal comparison](end.md) · [Rational control](root.py)

## The two-step rise

All vectors are real rows on the nonnegative integers with the ordinary square-sum norm. Put $B=U^2P$ and $G=BB^\top$. The matrix $U$ has diagonal 1, upper diagonal $\sqrt2,1,\ldots$ and all other entries zero. $P$ zeros the initial coordinate. The first row of $G$ starts with $10,4\sqrt2,\sqrt2$. Below the first row and to the right of the first column, the five diagonals are $1,4,6,4,1$.

For $x>4$, define
$$
 r=(x-2-\sqrt{x(x-4)})/2,\qquad
 s=(-x-2+\sqrt{x(x+4)})/2,\qquad
 u_j=\frac{r^{j+1}-s^{j+1}}{r-s}.
$$
Thus $r+1/r=x-2,\ s+1/s=-x-2,\ u_0=1,\ u_{-1}=0$. In the interval
$$
 L=4.03960177\le x\le 4.03960178=H
$$
we have $0<-s<r<1$. The function $x^2-10-8u_1-2u_2$ has strictly opposite signs at the endpoints by outward interval calculation. Choose a root $R$ and evaluate $r,s,u$ there.

The positive square-summable vector $v_0=(1,\sqrt2 u_1,\sqrt2 u_2,\ldots)$ satisfies $v_0G=R^2v_0$. The first coordinate is the root equation. For each other coordinate use the five-term recurrence, since $(2+r+1/r)^2=(2+s+1/s)^2=R^2$. At coordinate 1 the missing term is $u_{-1}=0$. This proves $\|B\|=R$. Indeed for a symmetric entrywise nonnegative matrix, multiplying $2x_ix_j\le x_i^2w_j/w_i+x_j^2w_i/w_j$ by its entries and summing bounds the quadratic form whenever the positive test vector satisfies $Gw\le R^2 w$. Use finite-support vectors and then continuity.

The squared length of $v_0$, by summing geometric series, is
$$
 N=\frac{2}{(r-s)^2}\left(\frac{r^2}{1-r^2}+
       \frac{s^2}{1-s^2}-\frac{2rs}{1-rs}\right)-1 .
$$
Write $v=v_0/\sqrt N$ and $M=G/R^2$. Then $vM=v$, $M$ is a symmetric positive contraction and $M$ preserves the orthogonal complement of $v$.

## The other block lengths

Write $D=U^\top$ and $A=UPD$. The positive test vector $(1,\sqrt2,\sqrt2,\ldots)$ gives $\|UP\|^2\le4$ using $A$. For plain triples we use
$$
 \|U^3\|^2\le65<4R^2.
$$
Here is the finite certificate for the first inequality. For $i\ge0$ put
$b_i(w)=\sum_{j\ge0}\binom6{3+j-i}w_j$, taking zero outside the binomial range. On a column $(w_0,\sqrt2 w_1,\ldots)$, $U^3D^3$ produces $2b_0-w_0$ and $\sqrt2 b_i$ for $i>0$, by multiplying the upper triangular bands.

Start all $w_j=100000$. Keep $w_0$ fixed. Simultaneously replace the rest by $\lceil b_i/65\rceil$ for 109 steps. The resulting sequence is constant from index 327 onwards, because one iteration can propagate a change only three places. [The checker](root.py) verifies positivity, $2b_0-w_0=6499118<6500000$, and $b_i\le65w_i$ through the last nonconstant input band. In the constant tail the coefficient sum is 64. This verifies the stated bound independently of convergence of the iteration.

A block of length $j$ is normalized by division by $R^{j/2}$. Every block in the [finite search](finite.md) is therefore a contraction. The two-letter blocks preserve their preferred directions exactly. A one-letter block has squared norm at most $4/R$, and a three-letter block at most $65/R^3<4/R$. Adding an orthogonal projection cannot increase the norm.

## The first single letter costs more than the generic bound

At the bottom of a repeated block the unit direction is $v$. After its normalized double rise it is $y=vB/R$. For either possible switch to a single-letter block,
$$
 1-\|vUP/\sqrt R\|^2>0.014,\qquad
 1-\|yPD/\sqrt R\|^2>0.014 .
$$
To see the margins, expand $4I-A$ at $v$. The quadratic form is $2\sum_{j\ge0}(u_j-u_{j+1})^2/N$. Retaining just the first difference gives the lower bound
$$
 1-4/R+\frac{2(1-u_1)^2}{NR}.
$$
At $y$ the first coordinate is zero and for $j\ge1$ the coordinate is $\sqrt2\,b_j/(R\sqrt N)$, with $b_j=u_j+2u_{j-1}+u_{j-2}$ here. On vectors whose first coordinate is zero, the quadratic form for $4I-DU$ is the sum of squared successive differences starting at coordinate 1. Retaining four differences gives
$$
 1-4/R+\frac{2}{NR^3}\sum_{j=1}^4(b_j-b_{j+1})^2.
$$
The [interval checks](../../EVIDENCE.md) put these lower bounds above 0.02606 and 0.01550 respectively.

## How close the two ends are

For $i=1,2$, let $x_i=e A^i D/R^{i+1/2}$ and $\alpha_i=\langle x_i,v\rangle>0$. Before division, the rows begin $(4,\sqrt2)$ and $(14,5\sqrt2,\sqrt2)$, with zeros thereafter. Their scalar products give the following bounds.

| $i$ | Squared projection $\alpha_i^2$ exceeds | Squared norm of $x_iM^{129}$ is at most |
|---:|---:|---:|
| 1 | 0.113828 | 0.113837 |
| 2 | 0.116093 | 0.116102 |

The first column uses the [geometric sum and interval checks](../../EVIDENCE.md), the second the integer row bounds at the two surviving cuts. Subtracting the columns shows that for every $k\ge129$,
$$
 x_iM^k=\alpha_i v+z,\qquad z\perp v,\qquad \|z\|\le0.003 .
$$
The projection stays fixed and the orthogonal error cannot increase. This is the uniform estimate used [in the final comparison](end.md).
