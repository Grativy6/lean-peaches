# Can a fixed number of widths get arbitrarily close?

[Summary](README.md) · [Minimum in the completion](../energy-limit/closure.md) · [Finite descent](../energy-limit/edge.md)

**No.** Fix the two positive-width Gaussian measurements with nonnegative allowances $p,d\le10^{-6}$, not both zero. For each fixed integer $m$ there exists a positive gap between the outside energy infimum $E_*(p,d)$ and every outside competitor using at most $m$ starting widths. The gap can depend on $m,p,d$. This conclusion concerns a fixed experiment. [A separate result](price.md) changes the precision.

Failure of attainment by itself does not prove this. Two nearly equal widths with opposite large coefficients can approach a derivative. The limiting field need not be a sum of the same number of pure exponentials.

## A weak limit remembers a differential equation

If the assertion failed, take a sequence of outside competitors with at most $m$ widths, tending to $E_*$. Use the earlier [compactness argument](../energy-limit/closure.md) to pass to a weak limit in $L^2(y\,dy)$, the space of finite starting energy. The limit is a minimizer in the completion, with tied peaks at a unique inner maximizer $s$ and at some exterior radius $R$. The earlier estimates keep $R$ finite for this fixed positive allowance. Write $\sigma$ for its sign.

Each starting profile solves a constant-coefficient differential equation on the open half-line. For its exponential rates $\lambda_j>0$ take
$$
 P(D)=\prod_{j=1}^m [\theta_j D+1-\theta_j],\qquad
 \theta_j=\frac{1}{1+\lambda_j},\qquad D=\frac{d}{dy}.
$$
Use $\theta_j=0$ in unused slots. Pass to a subsequence on which all $\theta_j$ converge in $[0,1]$. On every compact subinterval of $y>0$, convergence of the profiles in distributions follows by testing the weighted weak convergence against a smooth test divided by $y$. The coefficients of $P$ converge, so the limiting equation holds in distributions too. The polynomial is nonzero since $P(1)=1$, even if the degree drops.

A solution is a sum of polynomials times exponentials with real nonpositive exponents. One way to see this is to peel off the first-order factors, multiplying by the appropriate exponential before taking a primitive. A distribution with zero derivative is constant on an interval. Each repeated root introduces one more possible polynomial degree. A zero exponent gives a polynomial term ruled out by finite initial energy. The zero function cannot supply the required turn.

## Even the enlarged class cannot minimize

Write the limit as $\sum_a P_a(y)e^{-y/a}$ with distinct $a>0$ and let $d_0$ be the maximum polynomial degree. The heat evolution of each summand has the same degree at the updated width. This follows by differentiating the exponential heat formula in its positive rate. The coefficient of the highest degree remains nonzero.

Use the same four first variations as in [the finite proof](../energy-limit/edge.md), probed by $e^{-y/b}/b^2$ for arbitrary positive $b$. The energy row for a monomial of degree $j$ is, up to its coefficient,
$$
 \int_0^\infty y^{j+1}e^{-(1/a+1/b)y}\frac{dy}{b^2}
 =\frac{(j+1)!\,b^j}{(1+b/a)^{j+2}} .
$$
At a width with degree $d_0$ the row has a pole of order $d_0+2$. The pressure row uses time-one unweighted pairings, so its corresponding rational terms are proportional to $(b+2)^{j-1}/(1+(b+2)/(a+2))^{j+1}$. Their pole orders are at most $d_0+1$, including a possible simple pole at $-2$. The turn row has only simple poles. Thus after removing the speed comparison, the energy row must have coefficient zero in any relation.

The speed comparison is removed first exactly as before. With $v=1/(b+6)$ it contains $v^2(\sigma R e^{-R^2v}-s e^{-s^2 v})$. Clear rational denominators and use the identity theorem. Exponential decay as $v\to+\infty$ forces the polynomial part to vanish. The two distinct exponents force its coefficient to vanish too.

If the pressure and turn rows were proportional, the time-one profile would be proportional to the reference. Indeed testing against all $b>0$ gives a Laplace transform vanishing on an interval of positive rates. Uniqueness and the heat formula on exponential polynomials then force a proportional starting profile. Its turn is positive and its fastest ring is strictly inside, contradicting the tie.

The four variations are therefore independent. Choose directions giving a strict energy decrease and a strict gain at $R$ against $s$, with zero first variations of both readings. A second direction changes pressure with derivative one while leaving the turn fixed. Correct pressure by an amount of order the square of the first step, as in [the quadratic repair](../energy-limit/edge.md). The unique inner maximum and continuity give a strict gain over the entire inner disk. All directions live in the completion and the perturbed exponential polynomial has decaying speed. It would be a cheaper outside competitor there, contradicting minimality.

Consequently even indefinitely large coefficients, arbitrarily close rates or rates escaping to either endpoint cannot keep the number of widths bounded while energy tends to $E_*$ in this fixed model. No numerical rate for this fixed-allowance divergence is asserted.
