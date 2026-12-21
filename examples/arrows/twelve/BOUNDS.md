# Why the angle boxes enclose the points

[Search argument](SEARCH.md) · [Implementation](ranges.cpp) · [Algebra checked in Lean](Angles.lean)

The purpose of a bound is to keep **every** genuine point of a box. Excess width costs time only. The drawing and the random controls play no role in deciding which boxes can be removed.

## One-dimensional tables

The source uses closed intervals with integer endpoints in units of $2^{-51}$. Products use signed 128-bit intermediates and round the lower endpoint down and the upper endpoint up. Negative right shift is floor division in the selected C++20 implementation. Division uses a positive interval reciprocal with a lower floor and an upper floor plus one. Square roots use bracketed integer roots. A floating initial guess is corrected by integer comparisons. For a quantity known to be nonnegative, a slightly negative lower endpoint may be replaced by zero. Every denominator used by the setup is checked strictly positive.

For a range of total width $2\pi/d$ the initial center is $\pi/d$. Cosine and sine start from algebraic values at $\pi,\pi/2,\pi/3,\pi/5$ and their half angles. The half-angle formula takes the positive cosine, then divides the old sine by twice that cosine. The first halving of $\pi$ is supplied explicitly. Children are obtained by the addition formulas at the two half-width offsets. At level j, displacements of the angle from its center are at most $355/(113d\,2^j)$. The rational overestimate of $\pi$ is also checked in [basis.py](basis.py) by the alternating series for $16\arctan(1/5)-4\arctan(1/239)$. The floating width used for prioritizing the next split is separate.

The height $z(\theta)$ is monotone on $[0,\pi]$. The two enclosed endpoints and the algebraic height limits give the range. The program encloses $r=\sqrt{L-z^2}$ over the whole interval, including its possible maximum at zero.

## Moving the singleton

Use a subscript 0 for the center of the angular box. Work first at the central longitude. Let $\delta^2$ bound $(z-z_0)^2+(r-r_0)^2$ by taking the absolute coordinate differences separately. If the longitude subsequently changes by at most $\epsilon$, the squared distance between the two vectors is at most

$$
 \delta^2+r_{\max}^2\epsilon^2 .
$$

Indeed the extra term is $2rr_0(1-\cos(\lambda-\lambda_0))$, bounded by $r_{\max}^2\epsilon^2$. This is `Slice.err` followed by the first `hyp` in `Data::motion`.

## Moving a split pair

A split uses the plane perpendicular to $W=sN+cX$ with $c\in\{-1,0,1\}$. Its length d and the transverse radius b satisfy
$$
 d^2=s^2+c^2 L+2scz,\qquad b^2=L-d^2/4 .
$$
Enclose $b_{\max}$, $\Delta b=\max|b-b_0|$ and a positive $d_{\min}$.

At a fixed longitude the change of the unit meridian vector J is bounded by $\eta=\min(2,\delta/d_{\min})$ if X enters W, or zero if c is zero. In the meridian plane J is a fixed quarter-turn of the direction of W. For nonzero $w,w_0$, the identity
$$
 \|w-w_0\|^2=(\|w\|-\|w_0\|)^2+
 \|w\|\|w_0\|\left\|\frac{w}{\|w\|}-\frac{w_0}{\|w_0\|}\right\|^2
$$
gives the required normalization bound.

Let $D=\cos\psi\,F+\sin\psi\,J$ where F is the unchanged transverse unit tangent. The exact identity
$$
 \|D-D_0\|^2=(\cos\psi-\cos\psi_0)^2+(\sin\psi-\sin\psi_0)^2
   +\sin\psi\sin\psi_0\,\|J-J_0\|^2
$$
keeps the angle and tilt effects from being charged twice. If $\epsilon_\psi$ is the half-width of the split angle, put $s_*=\min(1,|\sin\psi_0|+\epsilon_\psi)$. A ball for the displacement of $V=bD$ has radius
$$
 \sqrt{(\Delta b)^2+b_{\max}^2(\epsilon_\psi^2+s_*^2\eta^2)}.
$$
This is the calculation in `dV`. The inequalities underlying it are in [Angles.lean](Angles.lean).

An azimuth rotation about the pole contributes at most its angle displacement times an upper bound on the distance to the axis. We take the smaller of the total length bound and the center's transverse length plus the movement radius already incurred and the rounding allowance. A fixed tilt is an isometry. A second azimuth, when required by a rotating shared block, is handled in the same way after the tilt. A free singleton independent of the shared orientation is left unchanged.

## Integer safety margin

The inner loop uses a grid of $u=2^{-22}$. The following error allowances are deliberately larger than required.

* A call to `mid` asserts that either endpoint of the setup interval is within $2u$ of its returned grid value. `top` is an upper bound. The checked angular-table entries include every dyadic cell through level fourteen.
* A grid product rounded down costs at most $u$ in absolute error. For a nonnegative upper bound `up` adds one grid unit. The square root in `hyp` is used only after the returned integer is checked by squaring. The split's sine bound includes three extra grid units. The ordering rejection uses a lowered sine, a lowered coefficient and an upper bound for $s-3z$.
* All moving vectors have exact length at most $\rho<1.18$. An estimated component formed by one product of a coefficient of magnitude at most 1.18 and a sine or cosine has error below $6u$. This includes input errors and one grid multiplication. Thus the initial three-vector error is below $11u$. Each two-dimensional rotation changes the error by at most an additional $7u$. Indeed the error in its two trigonometric entries gives operator norm error at most $2\sqrt2 u$, multiplied by an input length below 1.19. The two sums of two rounded products add at most $2\sqrt2 u$ more. At most three such rotations are applied. The $64u$ allowances used at intermediate horizontal lengths and the $128u$ per moving vector used at the end dominate the combined error.
* The five arrow expressions are stored as integer coefficients of $(h,A,X,Y)$ divided by four. For a subset, multiply each moving-vector radius by the absolute value of its coefficient. Each individual integer coefficient is checked to have magnitude at most 16 in the enumerated shifts. For a pair use the **sum or difference** of the coefficients before taking absolute values. This respects exact cancellation.
* A single point also includes an H vector, an h term, and the division by four. The H error is below $4u$ in norm, the h term at most $8u$, and the vector division costs below $2u$. The scalar radius division costs at most $u$. The target radius or chord rounded by `mid` costs at most $2u$. The extra $24u$ for one point and $52u$ for a sum or difference cover these terms.

As a size check, every visited range starts at level three or deeper on every angle. The largest angular half-width is below 0.4. A meridian displacement is bounded even by the crude $\sqrt{(2\rho)^2+\rho^2}<2.64$, and the tilt term is capped at two. The formulas above give movement bounds below six units per moving vector. The absolute integer coefficients are at most 16 before division by four and at most 32 when combined. These estimates keep the three-term radius accumulations in signed 32-bit range, and the squared distances in signed 64-bit range. The larger setup products use 128 bits. The replay has an optional sanitizer mode.

Finally, for a grid center v, desired nonnegative length a, and radius r including these allowances, reject only if
$$
 \|v\|^2>(a+r)^2\quad\text{or}\quad (r<a\ \text{and}\ \|v\|^2<(a-r)^2).
$$
Equality is retained. All quantities here are integers in the grid units. The distance test is independent of display precision.
