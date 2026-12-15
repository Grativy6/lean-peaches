# One common list of widths for eleven heat profiles

[Human result](README.md) · [Earlier outside witness](../energy-cost/upper.md) · [Sharper calculation](earlier.py) · Outward bounds

**Finite conclusion.** Under the one-ppm delayed-turn assumptions, at most 1,874,999 distinct positive widths suffice for an outside competitor of energy below 23,763.93994, at both true reading endpoints. At most 1,875,000 suffice when the energy itself must equal 23,763.94. This is an existence bound with unrestricted signed real strengths. The argument does not store a list of almost two million strengths.

## Which profile needs approximating?

Use the [earlier construction](../energy-cost/upper.md) at $R=730736.731$. The central part uses 34 widths including the two reference widths. In the initial energy space with measure $y\,dy$, squared radius $y$, define
$$
 L_{t,R}(y)=R K_t(R^2,y),\qquad
 Z=\sum_{i=0}^{10}q_i L_{3+2i,R}.
$$
Here $K_t$ is the [four-dimensional radial heat kernel](../energy-cost/heat.md). The coefficients $q_i$ are those of the polynomial
$\sum_{j=0}^{10}\ell^j(1/2-z)^j/(1+\ell/2)^{j+1}$ with $\ell=1.20882$.
Project $Z$ to zero signed turn by subtracting $T(Z)\,16B_0$, where $B$ is the nominal flow. The scalar multiplying this projected addition runs through $[741602.04975,741602.05000]$.

## Orthogonal expansion

Put $N=1874965,\ a=N/R^2$. Use the same orthonormal sequence for every heat time,
$$
 \psi_j(y)=\frac{2a}{\sqrt{j+1}}e^{-ay}L_j^{(1)}(2ay),\quad j\ge0 .
$$
The associated Laguerre polynomials are specified by
$$
 \sum_{j\ge0}L_j^{(1)}(s)z^j=(1-z)^{-2}\exp[-sz/(1-z)] .
$$
For completeness, multiplying two generating functions and integrating against $s e^{-s}ds$ gives $(1-zw)^{-2}$ near zero, proving orthogonality and the stated normalization. Each polynomial has degree $j$ with nonzero leading coefficient. A profile perpendicular to all these functions has all derivatives of its weighted Laplace transform zero at $a$, hence zero transform on the right half-plane. Fourier uniqueness on any positive vertical line gives the zero profile. All generating-function uses near zero are dominated by a polynomial times a decaying exponential.

Write
$$
 h=2at,\quad A=1+h,\quad D=1-h,\quad v=D/A,\quad X=2aR^2/(1-h^2).
$$
Heat takes $e^{-by}$ to $(1+2tb)^{-2}\exp[-by/(1+2tb)]$. Applying this at the generating function's rate $b=a(1+z)/(1-z)$ gives
$$
 \sum_{j\ge0} z^j\langle L_{t,R},e^{-ay}L_j^{(1)}(2ay)\rangle_1
 = \frac{R}{(A-Dz)^2}\exp\left[-aR^2\frac{1+z}{A-Dz}\right].
$$
Expanding again by the same generating function yields
$$
 c_j(t,R)=\langle L_{t,R},\psi_j\rangle_1
 =\frac{2aR}{A^2\sqrt{j+1}}e^{-X(1-h)/2} v^j L_j^{(1)}(X).
$$

## Use an earlier heat time to bound every omitted coefficient

Take $\tau=1/50,\ h'=2a\tau$, and
$R'=R\sqrt{(1-h'^2)/(1-h^2)}$. Then $R'>R$, the earlier pair $(\tau,R')$ has **exactly the same $X$**, and $v'=(1-h')/(1+h')>v>0$. For $j\ge N$ the polynomial factors match. Without dividing by possibly zero coefficients, we have
$$
 |c_j(t,R)|\le
 \exp[X(h-h')/2]\,(v/v')^N\,|c_j(\tau,R')|.
$$
Indeed $R/R'<1$ and $(1+h')/(1+h)<1$. Differentiating $\log((1-h)/(1+h))$ gives $-2/(1-h^2)\le-2$. [TailBound.lean](TailBound.lean) checks the ratio bound using the logarithm series, the transfer of each common coefficient including zeros, and summation over finite subsets. Parseval now gives for projection $\Pi_N$ onto the first $N$ terms
$$
 \|(1-\Pi_N)L_{t,R}\|_1
 \le \exp\left[\left(\frac{N}{1-h^2}-2N\right)(h-h')\right]
 \sqrt{\frac{g_{2\tau}}{R}},\qquad
 g_d=\frac1{2\sqrt{2\pi d}}.
$$
The norm used here is bounded by
$R'^2 K_{2\tau}(R'^2,R'^2)\le g_{2\tau}/R'$ **after squaring**. This uses just the first exact identity in [the heat calculation](../energy-cost/heat.md), $J_0/g_{2\tau}=\mathbb E\sqrt{(1-2\tau Z/R'^2)_+}\le1$. The angular Gaussian integral proving that identity works at every positive time. No large-time remainder formula is used at $\tau=1/50$.

[earlier.py](earlier.py) checks the exponent with rational numbers and bounds the combined truncation error, **including** the maximum scalar, by $7.884\,10^{-15}$ in initial norm. All eleven projections belong to a single space. The degree of the combined polynomial is at most $N-1$.

## From polynomial to genuine positive widths

For this fixed polynomial substitute $(1-e^{-\epsilon y})/\epsilon$ for its variable $y$. As $\epsilon\downarrow0$ this converges in the weighted initial norm after multiplication by $e^{-ay}$. The argument is between 0 and $y$, and a polynomial in $y$ times $e^{-ay}$ dominates the absolute value. Reserve another $10^{-15}$ of norm error **after scaling**. For some positive $\epsilon$ the resulting sum uses at most $N$ rates $a+j\epsilon$. Each rate gives one permitted starting width $1/(a+j\epsilon)$ after converting amplitudes to signed strengths. This step may entail severe cancellation. It makes no numerical conditioning claim.

The initial change before turn correction is now below $10^{-14}$. Heat to time one has operator norm at most $\sqrt{17/16}<1.04$ from the initial weighted space to ordinary $L^2(dy)$, as in the [earlier argument](../energy-cost/upper.md). Projecting away the turn is orthogonal at time one. The time-one difference stays below $e=1.04\,10^{-14}$. The zero-turn residual before the change has norm below $0.00016$ throughout the scalar interval. Twice pressure therefore changes by at most $2(0.00016)e+e^2$. The fixed reference part is orthogonal to that difference.

The turn error before projection is at most $e/\sqrt2<10^{-14}$, and $\|16B_0\|_1<8$. The projected initial difference is below $10^{-13}$. At time three each speed evaluation on the inner disk has norm at most $3/12$ by the heat kernel diagonal, and the one at $R$ has norm at most $\sqrt{g_6/R}<1$. The initial norm before the change is below 124. Charging these errors leaves the following strict margins.

| Test | Remaining clearance |
|---|---:|
| Twice pressure below target at lower scalar | $>2.68\,10^{-18}$ |
| Twice pressure above target at upper scalar | $>5.54\,10^{-18}$ |
| Signed speed at $R$ above every inner absolute speed | $>5.96\,10^{-12}$ |
| Initial energy throughout | $<23763.939936$ |

The scalar intermediate value theorem restores exact pressure. The turn was corrected exactly throughout. Thus $N+34=1874999$ widths suffice. The [narrow-pulse argument](../energy-cost/level.md) can raise the energy continuously to exactly 23,763.94 with both readings and the strict speed comparison intact. Its reference widths are already reserved, so this costs at most one more width. The three-width inside example has the opposite outcome with the same three exact numbers.

## A separate coefficient control

The first, looser count used $a=1999966/R^2$ and a coefficient circle of radius $\rho=1+s/R<A/D$, with $s=32$ at time 3 and 44 thereafter. On this circle put $Z=(A+D\rho)^2/|A-Dz|^2\ge1$. The modulus of the generating function relative to its value at $-\rho$ is $Z\exp[-d(Z-1)]$ with $d=aR^2(A-D\rho)/(AD(A+D\rho))\ge1$. This is at most one by the exponential bound, checked as [circle](WidthCost.lean). Cauchy followed by a geometric sum bounds the tail norm by
$$
 \frac{2aR\exp[aR^2(\rho-1)/(A+D\rho)]}
 {(A+D\rho)^2\rho^N\sqrt{(N+1)(1-\rho^{-2})}}.
$$
The initial test and one-slot reservation use $N=1999966$ and $1999965$, respectively. [The recurrence](tail.rs) samples actual coefficients in that second case and agrees numerically with the envelope. This control motivated the more efficient earlier-time estimate above.
