# Why the all-yes report costs the most to upgrade

[Setup and code](upgrade.md) · [Small checks](../../EVIDENCE.md) · [Human version](README.md)

Fix an integer $c\ge1$. For a nondecreasing sequence $0\le z_j\le j$ with $z_0=0$, consider the weighted count $W(z,c)$ from the [update argument](upgrade.md).

**Claim.** Its unique maximum is at $z_j=j$ for every $j$. Denote that count by $G_n(c)$.

There is a trap in arguing that bigger shapes always cost more. For six colors, $(0,1,2)$ gives 55 choices and $(0,2,2)$ gives only 31. A new cell can join two regions whose colors were formerly independent. The proof compares a general shape directly with the largest one.

## 1. Two paths and the gaps between them

Write a word of $n$ letters U and $n$ letters D with exactly $z_j$ letters U before the $j$-th D. Fill in any remaining U letters at the end. Every prefix has at most one more U than D. The full shape is $(UD)^n$.

A second word for $t_j\le z_j$ stays weakly below the first in the number of U letters used. The difference of those counts gives a nonnegative path from 0 to 0. On an upper U step the difference stays put or increases by one. On an upper D step it stays put or decreases by one. Each allowed difference path determines the second word.

The difference is positive exactly on the union of the half-open intervals of cuts
$$
 [j+t_j,\ j+z_j).
$$
Indeed those are the cuts where the second word has used its $j$-th D and the first has yet to do so. A nonempty interval starts a new excursion precisely when $j+t_j>(j-1)+z_{j-1}$, or $z_{j-1}\le t_j<z_j$. Touching intervals keep one excursion. Thus each excursion earns a factor $c$.

For $c=1$ the claim follows immediately by including every lower path in the full family. Any smaller shape omits the full path itself. Take $c\ge2$ below.

## 2. A bound on every word

Use matrices indexed by heights $0,1,\ldots$, acting on row vectors. Set $U=I+S,\ D=U^\top$, with $S_{0,1}=\sqrt c$, $S_{j,j+1}=1$ for $j\ge1$, other entries zero. Write $e=(1,0,\ldots)$. The required weighted count is $e\,\text{word}\,e^\top$. Every excursion pays $\sqrt c$ on departure from and return to height zero.

Let $A=UD$. It has diagonal $1+c,2,2,\ldots$ and off-diagonal $\sqrt c,1,1,\ldots$. Set
$$
 g_p=eA^pe^\top=G_p(c),\quad
 (c-1)r(1+r)=1,\quad 0<r<1,\quad
 \lambda=1+c+cr=2+r+1/r.
$$
The row $v=(1,\sqrt c\,r,\sqrt c\,r^2,\ldots)$ satisfies $vA=\lambda v$. The squared length of the projection of $e$ on this line is
$$
 a=\|v\|^{-2}=\frac{1-r^2}{1+(c-1)r^2}.
$$

Both $U,D$ have norm at most $\sqrt\lambda$. For finitely supported $x$, use
$2x_ix_j\le x_i^2 v_j/v_i+x_j^2 v_i/v_j$ with the nonnegative symmetric entries of $A$. Summation gives $xAx^\top\le\lambda\|x\|^2$. This bounds $U$, hence its transpose by duality. The bounds extend by continuity. Every finite word from $e$ uses finitely many heights. Only the geometric comparison vector needs the square-summable limit.

Because $A$ is positive semidefinite, projecting onto $v$ gives
$$
 g_p\ge a\lambda^p.
$$
Also $g_{p+1}\le\lambda g_p$ since $g_{2j}=\|eA^j\|^2$ and $g_{2j+1}=\|eA^j U\|^2$. The normalized sequence therefore decreases weakly.

## 3. The cost of the first wrong step

Define $d_p=\|eA^p D\|^2$. We show
$$
 d_p<a\lambda^{2p+1}\qquad(p\ge0).
$$
The difference $UD-DU$ is diagonal with entries $c,1-c,0,\ldots$. The first two coordinates of $eA^p$ are $g_p$ and $(g_{p+1}-(1+c)g_p)/\sqrt c$. The latter lies between zero and $\sqrt c\,r g_p$. Thus
$$
 \begin{aligned}
 d_p &=g_{2p+1}-c g_p^2+
 \frac{c-1}{c}\big(g_{p+1}-(1+c)g_p\big)^2\\
 &\le g_{2p+1}-\frac{c}{1+r}g_p^2 .
 \end{aligned}
$$
Here $1-(c-1)r^2=1/(1+r)$.

For $c\ge3$, use $g_1=1+c$ to obtain
$$
 \frac{d_p}{\lambda^{2p}}\le 1+c-\frac{c}{1+r}a^2<a\lambda.
$$
To check the strict inequality, substitute $(c-1)r(1+r)=1$. It reduces to
$$
 r^2(1+3r+r^2)(1+2r)<(1-r^2)^2(1+r).
$$
In this range $r<2/5$. The left side is at most 0.67968, while even $(1-r^2)^2$ exceeds 0.7056.

For $c=2$, the same matrix gives $g_7=12111$ and $d_0,d_1,d_2=1,27,515$. Use $0.618<r<0.619$, $4.236<\lambda<4.238$ and $a=1/\sqrt5>0.447$. The three small values satisfy the desired bound directly. For $p\ge3$,
$$
 \frac{g_{2p+1}}{\lambda^{2p+1}}
 \le \frac{12111}{\lambda^7}
 <0.495<a+\frac{2a^2}{(1+r)\lambda}.
$$
This proves the same strict bound on $d_p$. [Rational checks](../../EVIDENCE.md) cover the numerical inequalities.

## 4. Cut the word at both ends

Any nonalternating admissible word has the form
$$
 (UD)^p\,D\,M\,U\,(UD)^q .
$$
Remove all complete initial and final UD pairs. From height zero the remaining word cannot start UU, and a final D would have to be preceded by U since the height never exceeds one. Its first letter must therefore be D and its last U. The middle has $2(n-p-q-1)$ letters, possibly none.

Cauchy and the norm bound give
$$
 W(z,c)\le\sqrt{d_p d_q}\,\lambda^{n-p-q-1}
 < a\lambda^n\le g_n.
$$
The alternating word attains $g_n$. This proves the maximum and uniqueness.

## Scope

This is a hand proof of the extremal count. The conversion into a sharp information price uses independent support on each interval, including multiple people on one turn, as in [the construction](upgrade.md). The proof also gives the upper bound if that construction is disallowed. It need not give the sharp price then.
