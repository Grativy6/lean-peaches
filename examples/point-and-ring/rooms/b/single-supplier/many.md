# Four or more contributors, every chain length

[Shape and word definitions](count.md) · [Arithmetic checks](../../EVIDENCE.md) · [Three contributors](three.md)

**Theorem.** For $c=m-1\ge3$, the unique maximizing shape is $z_j=j$. The price before either name is known, or after the first specified name leaves, is $\lceil\log_2 g_{n-1}\rceil$ extra bits. Here $g_d=e(UPD)^de^\top$. This is a hand proof.

## Bounds on runs

Use the [projected word](count.md), $A=UPD$, and
$$
 r=1/(c-1),\quad \lambda=c^2/(c-1)=2+r+1/r,\quad a=1-r.
$$
The diagonal of $A$ is $c,2,2,\ldots$ and the first off-diagonal is $\sqrt c,1,1,\ldots$. The positive row
$v=(1,\sqrt c\,r,\sqrt c\,r^2,\ldots)$ satisfies $vA=\lambda v$ and $\|v\|^{-2}=a$.

For a symmetric nonnegative-entry matrix $M$, a positive vector $w$ with $Mw\le Lw$ bounds the quadratic form by $L\|x\|^2$. Multiply $2x_ix_j\le x_i^2w_j/w_i+x_j^2w_i/w_j$ by the entries and sum. Finite support suffices, followed by continuity. This gives $\|UP\|\le\sqrt\lambda$. Since $A$ is positive semidefinite, projection onto $v$ and the norm bound give
$$
 g_p\ge a\lambda^p,\qquad g_{p+1}\le\lambda g_p .
$$

The other two bounds needed are
$$
 \|U^2P\|^2\le\lambda^2,\qquad \|U^3\|^2\le\lambda^3.
$$
Here is a finite check for all $c\ge3$. Take $s=2,3$, $X=U^2P,U^3$ respectively. Test $XX^\top$ on the positive column with entries $w_0,\sqrt c\,w_1,\sqrt c\,w_2,\ldots$, where
$$
 (w_0,w_1,\ldots)=(100,37,22,13,9,8,8,\ldots).
$$
Put $b_i=\sum_{j\ge0}{2s\choose s+j-i}w_j$, using zero outside the binomial range. Multiplying the upper triangular bands and collecting the binomial coefficients gives $b_i$ after removing the scale at $i>0$. At $i=0$ the result is $\mathbf1_{s=3}w_0+c(b_0-w_0)$.

At $c=3$, the values from index 0 through 8 are

| $s$ | Entries after removing the scale |
|---|---|
| 2 | 2010, 723, 441, 247, 168, 137, 129, 128, 128 |
| 3 | 7900, 2577, 1852, 1103, 720, 571, 523, 513, 512 |

Each is at most $(9/2)^s w_i$. Later entries stay constant. For larger $c$, both $\lambda$ and $\lambda^s/c$ are nondecreasing, as follows by differentiation. The same tests suffice.

Split any complete peak $U^i P D^j$ into $U^iP$ and its counterpart $PD^j$, using $P^2=P$. Split off groups of three U letters from the left and three D letters from the right until one, two or three remain on each side. The bounds just proved give a factor of at most $\sqrt\lambda$ per letter. This covers any middle word consisting of whole peaks.

## A strict estimate at each end

For $p\ge0,\ \ell\ge1$ we claim
$$
 \|eA^pD^\ell\|^2<a\lambda^{2p+\ell}. \tag{1}
$$
By the three-letter bound it suffices to check $\ell=1,2,3$.

Write $f=eA^p$. The ratios $f_i/v_i$ are nonincreasing in $i$. This holds initially. If the current ratios are $u_i$, the next ones are
$c u_0+cr u_1$ at zero and $r^{-1}u_{i-1}+2u_i+ru_{i+1}$ for positive $i$. The new first difference is $(u_0-u_1)+r(u_1-u_2)$, and the others are nonnegative sums of successive differences. Thus $0\le f_i\le g_pv_i$.

**One extra D.** The diagonal difference $A-DU$ starts with $c-1,1-c$ and then vanishes. Hence
$$
 \|fD\|^2\le g_{2p+1}-\beta g_p^2,\qquad
 \beta=(c-1)(1-cr^2).
$$
For $c\ge4$, $c-a\lambda=c/(c-1)^2\le4/9$, whereas $\beta a^2\ge (5/3)(2/3)^2>4/9$. Use $g_{2p+1}\le c\lambda^{2p}$ to obtain (1).

For $c=3$, the squared norms at $p=0,1,2$ are $1,39,840$, all strictly below the bound. For $p\ge3$, use
$$
 g_7=19323< (9/2)^6\,(19/8),\qquad
 19/8=a\lambda+\beta a^2
$$
and monotonicity of $g_j/\lambda^j$.

**Two or three extra D letters.** Since $f\le g_pv$ entrywise,
$$
 \|fD^\ell\|^2\le g_p^2\lambda^\ell B_\ell(r),\qquad
 B_\ell(r)=r^{\ell-2}\big(1+r-(1+r)^{-\ell}\big)^2+\frac{r^{\ell+1}}{1-r}.
$$
Indeed the initial coordinate of $vD^\ell$ is $1+c((1+r)^\ell-1)$. Its other coordinates are $(1+r)^\ell v_i$. Sum their squares using the geometric series. Both $B_2,B_3$ are increasing on $0<r\le1/2$.

For $c\ge4$, use $B_2(1/3)=499/768$ and $B_3(1/3)=10891/36864$, both below $2/3\le a$. For $c=3$ and $p=0$ the squared norms are 1. For $\ell=2,p=1$ the squared norm is 84. The remaining cases follow from
$$
 B_2(1/2)(g_2/\lambda^2)^2=(221/162)(16/27)^2<1/2,\qquad
 B_3(1/2)(g_1/\lambda)^2=(2477/2916)(2/3)^2<1/2 .
$$
This proves (1).

## The comparison

For an admissible word other than $(UD)^d$, peel complete alternating pairs at both ends. The remaining word starts with D and ends with U, since the height is at most one. Collect its entire leading D run and trailing U run. In matrix form the count is
$$
 e A^p D^\ell\, M\, U^s A^q e^\top
$$
where $\ell,s\ge1$ and $M$ is a sequence of whole peaks, possibly empty. The projections on the peeled pairs remain in $A$. There are no unaccounted projections across the three new cuts.

Cauchy, (1) at each end and the middle norm bound make the scalar strictly smaller than $a\lambda^d\le g_d$. The alternating word attains $g_d$, proving the theorem. The argument needs $c\ge3$. The [eight-link example](README.md) shows the failure at $c=2$.
