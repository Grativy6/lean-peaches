# A conflicting family with at most 4,816 widths

[Count question](README.md) · [Arithmetic](bounds.py) · [Independent check](direct.py)

## A large evaluation from a finite polynomial

Let
$$
 L_j(u)=\sum_{i=0}^j(-1)^i{j\choose i}\frac{u^i}{i!}
       =\frac{e^u}{j!}\left(\frac{d}{du}\right)^j(e^{-u}u^j)
$$
be the ordinary Laguerre polynomial. The two forms agree by the product rule. Integrating by parts $j$ times against $e^{-u}L_j$ shows that every lower-degree polynomial is orthogonal to $L_j$ in the weight $e^{-u}$. Applying the same computation to $L_j$ itself gives squared norm one since its leading coefficient is $(-1)^j/j!$. Boundary terms vanish by the powers at zero and exponential decay at infinity.

Take $n=4815,\ x=9632$ and the orthonormal functions
$$
 \psi_j(t)=\sqrt x\,e^{-xt/2} L_j(xt),\qquad 0\le j<n .
$$
The function $f(t)=\sum_{j<n}\psi_j(1)\psi_j(t)$ satisfies
$$
 \frac{f(1)^2}{\int_0^\infty f^2}=f(1)=x e^{-x}\sum_{j<n}L_j(x)^2
 \in (1532.820058676089,1532.820058676090).
$$

For an integer check let $p_j=j!L_j(x)$. Comparing coefficients gives $p_0=1,\ p_1=1-x$ and
$p_j=(2j-1-x)p_{j-1}-(j-1)^2p_{j-2}$.
The accumulator $S_0=1,\ S_j=j^2 S_{j-1}+p_j^2$ equals $(j!)^2\sum_{i=0}^j L_i(x)^2$. For $N=2x$, bound $N!e^x$ by its integer partial sum through $N$ and that sum plus $x^N$. Every subsequent term ratio is below $1/2$. [bounds.py](bounds.py) uses these integer comparisons directly.

As a separate check, [direct.py](direct.py) constructs just $L_n,L_{n-1}$ by the alternating binomial formula with exact factorial scaling. It uses
$$
 x\sum_{j<n}L_j(x)^2=n\left[n(L_n(x)-L_{n-1}(x))^2+xL_n(x)L_{n-1}(x)\right].
$$
The identity follows by subtracting the expression at $n-1$ and using the recurrence, leaving $xL_{n-1}^2$. The second check uses decimal arithmetic only after evaluating the two integer polynomials.

## Replace derivatives by permitted widths

Write $f(t)=e^{-xt/2}P(t)$ with $\deg P\le n-1$. Replace $t$ in $P$ by $(1-e^{-\eta t})/\eta$, $\eta>0$. This expression is between zero and $t$, so an exponential times a fixed polynomial in $t$ dominates the resulting functions in $L^2$. They converge to $f$ in norm and at $t=1$. Each expands into at most $n$ decaying exponentials with rates $x/2+j\eta$.

Fix a sufficiently small positive $\eta$, expand and divide by the norm. This gives $h(t)=\sum b_j e^{-\mu_j t}$ with $\|h\|_2=1$ and $h(1)>\sqrt{1532.818}$. The strict margin is the reason a finite difference suffices. This step gives existence without a well-conditioned numerical coefficient list.

## Install those widths in the plane

Use $b=\sqrt{128}B(1,\cdot)$ from the [distance proof](../remote-radius/distance.md). Prescribe the normalized time-one profile
$$
 Y_T(y)=z'b(y)+\frac{\lambda}{T}h(y/T^2),\qquad
 z'=.99999000001,\quad\lambda^2=.0000299998,\quad\lambda>0 .
$$
Each remote term has physical starting width $a_j=T^2/\mu_j-2$, positive for large $T$, and strength
$(T^2/\mu_j)^2\,\lambda b_j/(T\sqrt{128})$.
The scaled reference adds one more width.

The remote term has norm $\lambda$ and inner product with $b$ tending to zero, since $h$ is bounded and $b$ integrable. Thus the normalized turn tends to $z'>.99999$ and pressure tends to $(z')^2+\lambda^2<1.00001$. The pressure slack is about $8\cdot10^{-11}$.

The signed time-three speed of the remote part divided by the reference peak is
$$
 \sqrt{8e}\,\lambda\frac rT
 \sum_j b_j(1+4\mu_j/T^2)^{-2}
   \exp\left[-\frac{\mu_j(r/T)^2}{1+4\mu_j/T^2}\right].
$$
It tends to zero uniformly for $r\le3$. At $r=T$ the limit is $\sqrt{8e}\lambda h(1)>z'+.0000024$, while the reference contribution there vanishes. The whole inner disk has maximum tending to $z'$. All three strict inequalities therefore hold simultaneously for a sufficiently large finite $T$. The same calculation applies to every fixed disk. These are actual initial Gaussian mixtures, with at most $4815+1$ widths and signed coefficients. Nothing bounds their startup energy or the size of the individual coefficients.

[Checked margins](../../EVIDENCE.md) · [What the leading coefficient means](limits.md)
