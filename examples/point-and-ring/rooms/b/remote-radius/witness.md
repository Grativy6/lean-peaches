# Making a genuine exterior maximum

[Setup and excluded radii](distance.md) · [Interval tests](bounds.py) · [Numerical check](direct.py)

## A comparison in the space of time-one profiles

Keep the notation of [the exclusion](distance.md). Set
$$
 R=15367.4666,\quad C=15367.467,\quad
 Q=L_R-L_2,\quad D=Q-\langle b,Q\rangle b,\quad
 \epsilon=4\cdot10^{-9}.
$$
The direction $D$ moves the two competing values apart without changing the measured turn. Choose
$$
 \beta=(1+\epsilon)/\|D\|^2,\qquad \theta=z+10^{-15},
 \qquad Y_*=\theta(b+\beta D).
$$
By the diagonal bounds and negligible overlap,
$\|D\|^2=K(R,R)+K(2,2)-2K(2,R)-(1-a_R)^2$.
The enclosure verifies $0<\beta<.00003001$ and
$$
 \langle b,Y_*\rangle=\theta>z,\qquad
 p-\|Y_*\|^2=p-\theta^2(1+(1+\epsilon)^2/\|D\|^2)>10^{-14}.
$$
[The projection identities](Rival.lean) justify the formulas. Define $w_s=\langle L_s,Y_*\rangle/\theta$. Then
$$
 w_R-w_2=a_R+\epsilon,\qquad
 w_s=a_s-\beta H(s)+\beta(K(s,R)-a_Ra_s),\quad H(s)=K(s,2)-a_s .
$$
The first comparison is insufficient by itself. We need a margin against every possible peak in the band.

## Let the inner crest move

On $1\le s\le3$, [128 interval cells](bounds.py) give $|H|<5,\ |H'|<1.5$. To reproduce the derivative, set $x=s^2/16$,
$$
 A(x)=(5+4x)P(x)+4xP'(x),\quad
 K(s,2)=\tfrac e4 s\,e^{-(s^2+4)/8}A(x)
$$
with $P$ as in [the paired calculation](../paired-error/README.md). Then
$A'=4P+(9+4x)P'+4xP''$.
The pressure convention here uses measure $dy$, not the radial energy measure.

The second derivative of $-\log a_s$ is $1/4+1/s^2\ge13/36$, with minimum of the function at 2. Hence $-\log a_s\ge13(s-2)^2/72$. From $e^x\ge1+x$ and $|s-2|\le1$ we obtain $1-a_s\ge13(s-2)^2/85\ge.15(s-2)^2$. Also $a_s\ge e^{-.625}/2$, so $w_s>0$ there. The remote products and $a_R$ are below $\eta=10^{-18}$. Thus
$$
 w_s-w_2\le-.15(s-2)^2+1.5\beta |s-2|+2\beta\eta
 \le (1.5\beta)^2/.6+2\beta\eta<3.4\cdot10^{-9}.
$$
The intended rival beats the entire band by more than $5\cdot10^{-10}$ in these units.

## Stop the maximum from moving too far

For $s\ge C$, put $d=s-R\ge.0004$. The off-diagonal estimate, $\sqrt{1+d/R}\le e^{d/(2R)}$ and $1+x\le e^x$ give
$$
 K(s,R)\le \kappa R\exp\left(
 d/(2R)-d^2/8+d^2/(4R^2)+15/R^4
 \right).
$$
The exponent decreases from the left endpoint. Call this right-hand side at $d=.0004$ the constant $U$. All terms in the heat products are nonnegative. Therefore
$$
 |w_s|\le2\eta+\beta U+\beta\eta,\qquad
 w_R\ge\beta K(R,R)-\beta\eta .
$$
The bound $\beta(K(R,R)-U)-2\eta-\beta\eta>4.8\cdot10^{-9}$ in the check leaves room for the additional $\beta\eta$. The far advantage exceeds $4\cdot10^{-9}$ uniformly.

## Return to actual finite mixtures

The vector $Y_*$ is a comparison device. To obtain an admissible starting field, use the stronger norm
$\|f\|_+^2=\int_0^\infty(1+y)f(y)^2\,dy$.
The comparison vector belongs to this space by Gaussian decay for fixed radii. This norm controls both readings and **all** the signed speeds simultaneously. Indeed
$$
 \int_0^\infty \frac{L_s(y)^2}{1+y}\,dy
 \le 2e\,s^2 \int_0^\infty k_s(y)/y\,dy
 =2e(1-e^{-s^2/4})\le2e .
$$
Use $k_s\le1/4$ and integrate the nonnegative heat series term by term. At $s=0$ the speed functional vanishes. Thus Cauchy gives a uniform speed error at most $\sqrt{2e}$ times the stronger norm error.

Finite linear combinations of $e^{-\lambda y}$ for $0<\lambda<1/2$ are dense in this stronger space. If $f$ is orthogonal to all of them, the integral of $f(y)(1+y)e^{-\lambda y}$ is analytic for $\Re\lambda>0$ by exponential domination and Cauchy. It vanishes there by uniqueness. In particular the finite signed measure $f(y)(1+y)e^{-y}\,dy$ pushed to $[0,1]$ by $x=e^{-y}$ annihilates every monomial. Polynomial approximation of continuous functions forces this measure to vanish. Thus $f=0$ almost everywhere.

Each such exponential is a legitimate time-one term with starting width $1/\lambda-2>0$ and suitable signed coefficient. Approximate $Y_*$ closely enough to preserve the strict pressure and turn margins and both uniform speed comparisons. The [transfer lemma](Boundary.lean) uses one third of the strict gap at either end. For the rest of the radii through 15,367.466 use the count-free exclusion on the approximating flow itself. It has a continuous absolute speed tending to zero at infinity and has positive speed at $R$, so its maximum exists. Every maximizer lies in $(15367.466,15367.467)$.

This step is existential. It supplies no short list of coefficients and no bound on the kinetic energy required at startup. The [count example](../width-gap/witness.md) has a different construction and sends its distant ring arbitrarily far out.
