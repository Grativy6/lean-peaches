# Five widths that move the peak by just over a millionth

[Question](README.md) · [General construction](escape.md) · [Rational and interval checks](controls.py) · [Independent solve](independent.py)

Fix $T=5/4$, $M=7/2$. We build a finite Gaussian mixture matching all three center pressures and both signed turns of $B=G_2$ exactly. Its unique fastest radius at time 3 lies in the open interval $(2.000001,2.000002)$. This witness illustrates a change in exact radius. It is separate from the distant-ring existence proof.

## Four fixed widths and a moving one

Use $\|H\|^2=D_0(H)$, $\Phi(H)=2D_0(H)+8D_1(H)-(81/8)D_T(H)$, and the primitive $A_t$ of [the construction](escape.md). At the four nonzero times $t=1,3,5/4,7/2$, interpolate prescribed differences $A_t-A_0$ on widths $2,6,5/2,7$. The response of a unit width $a$ is $-t/[a(a+2t)]$. This matrix is invertible by the Cauchy formula or by factoring $t$ and $1/a$ and interpolating rational functions.

Write $J_0,J_1$ for the two mixtures interpolating $(1,1,0,1)$ and $(0,1,0,1)$ in that order. Also let $P_t$ denote the column interpolating just the corresponding unit vector. For $15\le x\le25$ use
$$
 N_x=2x^3 G_{x^2}+\sum_t \frac{2tx}{x^2+2t}P_t.
$$
Its four differences vanish. This is the component of the unit field $2x^3 G_{x^2}$ orthogonal to the four fixed widths in the pressure norm at zero. Indeed
$$
 \langle H,G_{2t}\rangle_{D_0}
 =\tfrac12\int H(0,q)G_{2t}(0,q)\,dq
 =I_{0,t}(H)/(4t^2).
$$
Thus $\|N_x\|\le1$ over the entire interval.

## Exact matching

Set $\epsilon=10^{-6}$ and $r=1.001\epsilon$. Solve
$$
 H_x=\epsilon N_x+2D_0(H_x)J_0+8D_1(H_x)J_1 .
$$
The [exact checks](../../EVIDENCE.md) give $\|J_0\|<60,\ \|J_1\|<15$ from the rational pairing formula
$$
 D_s\left(\sum c_iG_{a_i}\right)=
 \sum_{i,j}\frac{c_ic_j}{2u_i u_j(u_i+u_j)},\qquad u_i=a_i+2s.
$$
Hence $K=240$ bounds the coefficient of the quadratic correction. The correction maps the radius-$r$ ball back inside it after adding the seed, with contraction constant at most $2Kr=.00048048$. This holds even if an extra neutral seed of norm at most $10^{-10}$ is added. We use no extra seed for this five-width calculation.

The solution depends continuously on $x$ in the pressure norm. The rational endpoint pairings give $\Phi(N_{15})>.0612$ and $\Phi(N_{25})<-.0411$. The perturbation of either balance after scaling and correction, divided by $\epsilon^2$, is at most
$$
 (2+8+81/8)(\epsilon+r)(10^{-10}+Kr^2)/\epsilon^2<.014 .
$$
So some $x$ gives $\Phi(H_x)=0$ by the intermediate value theorem. The [balance identity](balance.md) now supplies the fifth reading. The reference width 2 is already among the four fixed ones. The solution $F=B+H_x$ therefore uses at most five starting widths.

## A strict displacement

For the signed speed $v_A(s)=s A(3,s^2)$, the derivative at 2 of a basis term is
$$
 v'_{G_a}(2)=\frac{1-8/(a+6)}{(a+6)^2}\exp[-4/(a+6)] .
$$
The checker first encloses the four fixed column derivatives, then covers $[15,25]$ by 8,192 closed subintervals. It bounds $|v'_{J_0}(2)|<5$, $|v'_{J_1}(2)|<2$, so the correction contributes at most $26r^2$. Since $v'_B(2)=0$, the full signed derivative satisfies
$$
 1.05\cdot10^{-8}< v'_F(2)<1.75\cdot10^{-8}.
$$

The [translation estimate](../pressure-rank/bound.md) bounds $|v_{H_x}|$ everywhere by $\sqrt{10}\,r$, since $H_x$ also uses at most five widths. Twice this error is below the reference peak’s advantage over every point outside $(1,3)$.

On the band, heat evolution from time zero is a four-dimensional Gaussian average of $H_x(0,|s e_1+Z|^2)$ with variance 3 in each coordinate of $Z$. Condition on two coordinates as in the [heat comparison](../paired-error/README.md). The density of squared radius is at most $1/6$, so the root mean square of that input is at most $r/\sqrt3$. Differentiating the translated Gaussian density once and twice gives multipliers $Z_1/3$ and $Z_1^2/9-1/3$, with mean squares $1/3,2/9$ respectively. By Cauchy the second derivative of signed speed is bounded in magnitude by
$$
 (2/\sqrt3+s\sqrt2/3)r/\sqrt3<2r .
$$
This last bound concerns the perturbation $v_{H_x}$. The reference angular factor stays above $r$, and
$$
 v''_B(s)=-2s(3-s^2/4)e^{-s^2/8}/512
$$
is negative with magnitude greater than $2r$ throughout the band. Thus the full speed is positive and strictly concave there. On $[2,2.000002]$ the magnitude of its second derivative is between .009 and .010. The derivative is still positive at 2.000001 and is negative at 2.000002. This proves the location and uniqueness.

## Numerical control

[The second solver](independent.py) uses the original pressure and turn formulas, four-dimensional Newton steps for the starting strengths, bisection on the last pressure and then bisection on the speed derivative. With 75-digit arithmetic it obtains $x\approx19.694464162955145$, radius **2.00000141864826647**, and a maximum reading residual below $6\cdot10^{-59}$. The [log](../../EVIDENCE.md) gives rounded coefficients. The sign change proves existence. The rounded values are for checking the scale.
