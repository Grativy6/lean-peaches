# Two flows can share even the true readings

[One-ppm lower estimate](rounded.md) · [Polynomial computation](laguerre.py) · Independent comparison

Use pressure time $s=1$, $x=21/16,\ y=77/16$, $K=E_y-E_x$ as in [the fixed clock calculation](threshold.md). The pressure inner product is half the ordinary squared-radius integral and $\|K\|^2=1$. Prescribe the **exact** pair
$$
 \epsilon=10^{-6},\quad P=(1+\epsilon)/256,\quad T=(1-\epsilon)/16,
 \qquad \eta=P-T^2=(3\epsilon-\epsilon^2)/256.
$$
It lies on the allowed edges of both rounding intervals. Both examples below have these precise values. Each measurement is therefore identical even before any further rounding.

## A two-width solution inside the band

Set $J_0=E_x/x-E_y/y$. The inner products of exponentials give $\langle J_0,K\rangle=0$ and $\|J_0\|^2=1/(xy)$. Choose
$$
 F(1,\cdot)=TK+\sqrt{\eta xy}\,J_0 .
$$
Both lags exceed 1, so this profile has positive starting widths. Its pressure and turn are exactly $P,T$. The [lower estimate](rounded.md) puts every maximum inside the band. [Direct evaluation](direct.py) places its peak near 2.92497908.

## Enough evaluation at one point

Take $n=223120$, $b=2n$. The ordinary Laguerre polynomials $L_j$ give orthonormal functions
$$
 \psi_j(u)=\sqrt b\,e^{-bu/2} L_j(bu),\qquad 0\le j<n .
$$
The [earlier witness proof](../width-gap/witness.md) derives orthogonality and the finite-difference approximation. The normalized sum proportional to $\sum_{j<n}\psi_j(1)\psi_j(u)$ has ordinary $L^2$ norm 1 and value at 1 with square
$$
 D=b e^{-b}\sum_{j<n} L_j(b)^2
   =n^2 e^{-2n}\big[L_n(2n)^2+L_{n-1}(2n)^2\big].
$$
The second equality follows from the three-term recurrence by telescoping, using $b=2n$. The integer enclosure gives $71021.352701136<D<71021.352701137$. A direct sum with 84 decimal digits agrees.

For the numerical enclosure set $p_j=j!L_j(b)$, $p_0=1$. Multiply the matrices
$$
 \begin{pmatrix}2j-1-b&-(j-1)^2\\1&0\end{pmatrix}
$$
in descending order $n,\ldots,1$ against $(1,0)^\top$ to obtain $p_n,p_{n-1}$. Divide $p_n^2+n^2p_{n-1}^2$ by $((n-1)!)^2 e^{2n}$. [laguerre.py](laguerre.py) uses a balanced product tree. Each matrix keeps integer lower and upper endpoints and a common power of two. Truncation always rounds outwards. The exponential is enclosed by a Taylor sum at argument below 1 and repeated squaring. No large list of physical coefficients is stored.

Writing the normalized sum as $e^{-bu/2}Q(u)$, replace $u$ inside $Q$ by $(1-e^{-hu})/h$ with $h>0$. Dominated convergence and pointwise convergence at 1 permit a sufficiently small $h$. After renormalization this gives a finite sum $f(u)=\sum_{j=1}^n b_j e^{-\mu_j u}$ with distinct positive rates, $\int f^2=1$ and $f(1)>\sqrt{71021.35}$. The polynomial degree was at most $n-1$, so no additional terms are needed.

## Put the extra speed far away without changing either number

Let $B$ be the exact display solution, whose peak speed $M$ is between 0.040799084754 and 0.040799084755. The comparison gives
$$
 \frac{(1-\epsilon)^2 M^2}{2\eta}<71021.34.
$$
Prescribe $W_L(1,q)=f(q/L^2)/L$. For sufficiently large $L$ the starting widths $L^2/\mu_j-2$ are positive. Give the corresponding terms strengths $(L^2/\mu_j)^2b_j/L$. Their pressure norm squared at 1 is $1/2$. Since $K$ is integrable and $f$ bounded, their turn $T(W_L)$ is $O(1/L)$.

Project away exactly that turn by setting $Z_L=W_L-T(W_L)K$ at time 1. This uses the *same* two starting widths needed for $K$. Then $Z_L$ is orthogonal to $K$ and $\|Z_L\|^2\to1/2$. Set
$$
 F_L(1,\cdot)=T K+\sqrt{\eta}\,Z_L/\|Z_L\|.
$$
The pressure and turn now equal $P,T$ for every sufficiently large finite $L$.

On any fixed disk the speed of $W_L$ at time 3 tends uniformly to zero. At radius $L$ its signed speed tends to $f(1)$, by substitution of the widths in the physical Gaussian formula. The projection correction tends to zero uniformly in speed. Thus the limiting speed at that distant radius exceeds the limiting maximum on the fixed disk, since
$$
 \sqrt{2\eta}\,f(1)>(1-\epsilon)M .
$$
Choose $L$ large enough for the strict separation on the desired disk. Every fastest radius then lies beyond it. The total number of widths is at most $n+2=223122$. This is a finite existence proof by limits. It gives no economical coefficient sizes, initial energies or specific dilation radius.
