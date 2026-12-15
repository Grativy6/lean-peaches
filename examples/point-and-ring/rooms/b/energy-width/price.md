# Widths needed for a specified energy premium

[Summary](README.md) · [Band calculation](spectrum.md) · Outward brackets · Independent quadrature

## What changes and in what order?

Use the [delayed pressure and turn](../energy-limit/uniform.md). Let $E_*(p,d)$ be the infimum of starting energies permitting an exterior fastest radius. For $\Delta>0$ write $n_\Delta$ for the smallest number of distinct initial Gaussian widths allowing an escape at energy at most $(1+\Delta)E_*(p,d)$. Such a number exists by the definition of the infimum. The coefficients may be signed and unbounded. Use the scales
$$
 \eta=(p+2d-d^2)/128,\quad
 x_*=\frac1{\sqrt{\lambda_*}\Gamma},\qquad
 R_*=\frac{M^2 x_*}{\eta}.
$$
Here $M$ is the nominal fastest speed. $R_*$ is the leading radius of a least-energy sequence as precision improves. Its numerical value is expressed in the fixed workshop units. The [unrestricted result](../energy-limit/frontier.md) gives $\Gamma=0.08839895059\ldots$, $\lambda_*=1.20882274753\ldots$ and $2\eta E_*/(\pi M^4)\to1/\Gamma^2$.

First take $p,d\to0$ with $\eta>0$ and $\Delta$ fixed. Define $Y=(1+\Delta)/\Gamma^2$. Then the limit exists and equals
$$
 \boxed{
 W(\Delta)=\lim \frac{n_\Delta}{R_*}
 =\frac1{x_*}\inf_{c,x>0}
 \left\{cx:\quad (Y/x+\lambda x)\,C_c(\lambda)\ge1
 \ \text{for every }\lambda\ge0\right\}.
 }
$$
The normalized count is a number per unit of the reference radius scale. It is not a ratio to the smallest count at unrestricted energy.

For the lower bound, pass to any subsequence with bounded scaled count. The earlier radius estimates keep $x=\eta R/M^2$ in a compact positive interval. Extract a limit for $m/R$, and use [necessity](spectrum.md). For the upper bound increase a feasible $c$ slightly while keeping $x$ fixed. The minimum required scaled energy then drops strictly, since the integral $C_c$ grows strictly and the new optimizing dual weight is finite. More explicitly the pressure floor $1/\int_{-c}^c u^{-1}d\mu$ decreases strictly. The dual function $x/C_c(\lambda)-\lambda x^2$ now tends to minus infinity as $\lambda\to\infty$, and is strictly smaller at every finite weight. Slightly decreasing the pressure budget still leaves a strict energy margin by continuity away from the floor. Apply the [finite construction](spectrum.md) and then let the increase of $c$ tend to zero. The strict gap absorbs the difference between the limiting and true energy thresholds. The same leading count works when both numerical reading endpoints are imposed exactly.

## How the price grows as the premium disappears

Only after the first limit take $\Delta\downarrow0$. Define
$$
 J_c(\lambda)=2\sqrt\lambda\,C_c(\lambda),\qquad
 \Gamma_c=\max_{\lambda>0}J_c(\lambda).
$$
The least scaled energy at fixed band $c>0$ is $1/\Gamma_c^2$. Indeed choosing $\lambda=Y/x^2$ in the necessary inequality gives $1\le\sqrt Y J_c(\lambda)$. At a maximizer $\lambda_c$, differentiation gives $a_c=\lambda_c b_c$ in the notation of [the spectrum calculation](spectrum.md). Its explicit optimizer realizes the lower value with $x_c=1/(\sqrt{\lambda_c}\Gamma_c)$.

The maximum exists since $J_c$ tends to zero at both ends. The functions are bounded by $J_\infty$, which vanishes at both ends as well. Compactness away from those ends gives continuity in positive $c$. Increasing $c$ increases $J_c$ strictly at every positive weight. Thus $\Gamma_c$ increases strictly from zero to $\Gamma$, the limit at zero following for example from $2\sqrt\lambda/(1+\lambda u)\le1/\sqrt u$. There is a unique $c_\Delta$ with $\Gamma_{c_\Delta}=\Gamma/\sqrt{1+\Delta}$. Every feasible pair has $c\ge c_\Delta$. At this band the least-energy profile is feasible.

[The unrestricted maximum](../energy-limit/frontier.md) at $\lambda_*$ is unique and nondegenerate. In particular $J_\infty'=D/\sqrt{\lambda}$, with
$$
 D=\int\frac{1-\lambda u}{(1+\lambda u)^2}d\mu,\qquad
 D'=\int\frac{u(\lambda u-3)}{(1+\lambda u)^3}d\mu.
$$
On $[1,1.5]$, $D'\le-1.5g_8/(2.5)^3$. Integration from the root gives
$$
 \Gamma-J_\infty(\lambda)\ge
 \frac{1.5g_8}{2(2.5)^3\sqrt{1.5}}(\lambda-\lambda_*)^2 .
$$
For the premiums in the table below the resulting interval lies strictly inside $[1,1.5]$. Monotonicity on either side of the unique maximizer excludes points beyond its endpoints. Thus any feasible $Y/x^2$, and the maximizing weight at $c_\Delta$, equal $\lambda_*+O(\sqrt\Delta)$. We get
$$
 W(\Delta)=c_\Delta(1+O(\sqrt\Delta)).
$$

To compute the band, sandwich $\Gamma-\Gamma_c$ by the tails $J_\infty-J_c$ evaluated at $\lambda_c$ and $\lambda_*$, respectively. Since $\lambda_c\to\lambda_*$ and the denominator on the omitted part tends uniformly to one, the tails are asymptotic to
$$
 \frac{2\sqrt{\lambda_*}}{\pi}\int_c^\infty e^{-12s^2}\,ds
 \sim \frac{\sqrt{\lambda_*}}{12\pi c}e^{-12c^2}.
$$
Consequently $\Delta\sim A e^{-12c_\Delta^2}/c_\Delta$ with $A=\sqrt{\lambda_*}/(6\pi\Gamma)$. Writing $L=\log(1/\Delta)$ with natural logarithms gives
$$
 \boxed{12W(\Delta)^2=L-\tfrac12\log L+\log(A\sqrt{12})+o(1).}
$$
In particular the extra count in units of $R_*$ grows like the square root of a logarithm. This is an iterated limit. At fixed positive measurement tolerance, [a different argument](fixed.md) proves divergence without assigning this rate to it.

## Numerical checks on the limiting formula

| Allowable energy premium $\Delta$ | Bounds on $c_\Delta$ | Bounds on $W(\Delta)$ |
|---:|---:|---:|
| $10^{-3}$ | 0.737508–0.751572 | 0.702080–0.794644 |
| $10^{-4}$ | 0.856976–0.863218 | 0.843186–0.877904 |
| $10^{-6}$ | 1.052599–1.054616 | 1.050863–1.056365 |
| $10^{-8}$ | 1.217143–1.218181 | 1.216942–1.218382 |
| $10^{-10}$ | 1.362527–1.363215 | 1.362504–1.363238 |
| $10^{-12}$ | 1.494247–1.494850 | 1.494244–1.494852 |

The separate [one-ppm calculation](floor.md) fixes display errors. The $10^{-6}$ row here fixes a relative **energy** premium while display errors tend to zero.

[limits.py](limits.py) obtains a weight interval $[\lambda_-,\lambda_+]$ from the quadratic inequality and [moment enclosures](../energy-limit/constants.py). For the lower band test, if $c_\Delta\le c$, the missing mass at the maximizing weight is at least the integral from $c$ to infinity times $2\sqrt{\lambda_-}/(\pi(1+\lambda_+e^{-4c^2}))$. For the upper band test use the tail at $\lambda_*$ with the denominator replaced by one. Integration by parts bounds the Gaussian integral between $e^{-12c^2}/(24c+1/c)$ and $e^{-12c^2}/(24c)$. Multiply the band endpoints by $\sqrt{(1+\Delta)\lambda_*/\lambda_\pm}$, using the larger weight for the lower count. The constant $A\sqrt{12}$ lies between 2.285723547866 and 2.285723547867.

[Direct Gaussian quadrature](direct.py) independently locates $c_\Delta$ and computes the count of a feasible limiting profile there. That particular profile need not minimize the count. The [results](../../EVIDENCE.md) lie in all six outward brackets.
