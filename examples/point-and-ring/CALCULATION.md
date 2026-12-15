# When did it get there?

[Experiment](index.html) · [Guide](README.md) · [Theorem map](MAP.md)

Draw a chalk circle of radius 2 on a window above the fluid. Follow three things through the glass.

| Observation in the reference run | Time |
| --- | --- |
| A particle changes sides of the chalk line | Never |
| Kinetic energy outside the line reaches its maximum | $2\sqrt3-3 \approx 0.4641$ |
| The circle of greatest speed reaches the line | $3$ |

The initial Gaussian already has a tail beyond the line. The middle time is the **turnover** of an existing energy balance. There is no sharp arrival front.

## The flow

Use unit density in a plane and measure energy per unit depth. Let $a>0$ be the starting squared width, $\nu>0$ the kinematic viscosity, $C$ the signed strength, and $t\ge0$. Set

$$
q=x^2+y^2,\quad s=a+4\nu t,\quad
\omega=\frac{C}{s^2}\exp(-q/s),\qquad
U=\omega(-y,x),\quad p=-\frac{s}{4}\omega^2 .
$$

Here $\omega$ is angular speed with sign. The vorticity is $2(1-q/s)\omega$. Differentiating the Cartesian components gives

$$
\nabla\cdot U=0,\qquad
\partial_t U=\nu\Delta U,\qquad
(U\cdot\nabla)U=-\omega^2(x,y)=-\nabla p.
$$

Together these give the unforced incompressible Navier–Stokes equations. No division by radius occurs at the center. The positive width makes the formulas smooth. [Motion](Motion.lean) checks the pointwise equations.

For a particle moving with the fluid, the derivative of its squared radius is $2(x,y)\cdot U=0$. At radius $r>0$ the accumulated angle is

$$
\Delta\theta=\frac{C}{4\nu r^2}
\left(\exp(-r^2/s)-\exp(-r^2/a)\right).
$$

The center stays at rest. The [painted path](Paint.lean) differentiates to the fluid velocity.

## The ring and its price

Squared speed is $C^2 q\exp(-2q/s)/s^4$. For $C\ne0$ it peaks uniquely in **radius** at $R^2=s/2$ because $z\exp(-z)$ peaks strictly at $z=1$. The full circle shares that speed. With the usual polar area element, the kinetic energy and peak speed obey

$$
E=\int_0^\infty \pi r |U|^2\,dr=\frac{\pi C^2}{8s^2},
\quad V^2=\frac{C^2}{2e s^3},
\quad E=\frac{\pi e}{2}R^2V^2,
\quad \frac{E(t)}{E(0)}=\left(\frac{R(0)}{R(t)}\right)^4.
$$

In the reference run $a=2,\nu=1/2,C=1$, doubling the radius takes three time units. Speed at the crest falls eightfold. Energy falls sixteenfold. The second picture in the browser adjusts its color scale to the current peak, so the crest stays bright.

## What crosses the chalk line?

Fix $b>0$ and write $z=2b^2/s$, $G=\pi C^2/s^3$. Integrating over radii greater than $b$ gives

$$
E_{\rm out}=E(1+z)e^{-z},\qquad
D_{\rm out}=\nu G(1+z+z^2/2)e^{-z}.
$$

Here $D_{\rm out}$ is the dissipation rate obtained from the symmetric velocity gradient $D=(\nabla U+\nabla U^\mathsf{T})/2$. At radius $r$, $2D:D=(2r^2/s)^2\omega^2$. Integrating $\nu|\nabla U|^2$ over the entire plane gives the same total loss $\nu G$. The exterior integrals of the two densities differ. Using one density with the other's surface term would give the wrong balance.

Velocity has zero normal component. Pressure does no work across the line, and no kinetic energy is carried by mass crossing it. The shear traction does work. Writing $u_\theta=r\omega$, the outward power is

$$
P=-2\pi b\nu\,u_\theta(b)
\left(\partial_r u_\theta(b)-u_\theta(b)/b\right)
=\nu G z^2e^{-z}.
$$

This is positive for every nonzero member at every finite time. Yet the exterior can lose energy.

$$
\frac{dE_{\rm out}}{dt}=P-D_{\rm out}
=\frac{\nu G}{2}e^{-z}(z^2-2z-2).
$$

For $b=2$ in the reference run, $z=4/(1+t)$. It decreases through $1+\sqrt3$ at the time in the opening table. The gain outside is then about 23.74% of the initial exterior energy. The accelerating or decelerating particles on either side have kept their radii.

[Budget](Budget.lean) and [Transport](Transport.lean) start the integration from radial formulas with the standard circumference factor. The area change of variables is part of the mathematical interpretation. Lean checks the radial integrals, the Cartesian identities, the stress contraction and the balance. [Paint](Paint.lean) proves strict increase and decrease on the two time intervals.

## Let it run forever

Set $F(z)=(6+6z+3z^2+z^3)e^{-z}$. Then $F'(z)=-z^3 e^{-z}$. As time increases, $z$ decreases from $z_0=2b^2/a$ to zero. [Passage](Passage.lean) checks

$$
W=\int_0^\infty P\,dt=\frac{\pi C^2}{16b^4}(6-F(z_0)),
\qquad
0\le W\le E(0)\frac{3a^2}{b^4}.
$$

The smaller the source, the less work gets past any fixed circle at bounded starting energy. Even allowing arbitrary strength choices $C=C(a)$ cannot evade this bound if $E(0)$ stays bounded. For every positive target $W_0\le W$ we need $E(0)\ge W_0 b^4/(3a^2)$. This counts mechanical work across the circle. The energy present there at the start is a separate term.

At fixed nonzero $C$, shrinking $a$ sends the starting energy to infinity. Instead take $C=ka$ to hold $E(0)=\pi k^2/8$ fixed. At any fixed positive time, peak speed goes to zero while $R^2$ tends to $2\nu t$. The limiting zero field has no preferred crest. On the faster clock $t=\tau a/\nu$ the energy fraction is $(1+4\tau)^{-2}$ for $k\ne0$. A particle starting at $r^2=a/2$ turns through the same angle at a given $\tau$ for every $a$. These comparisons use different observations of the same family.

## When a picture disappears

A recorder keeps $R^2$ exactly when $V\ge\delta$, for a calibrated positive cutoff $\delta$. If initially visible, the continuously decreasing peak has a last detected time $t_*$ with $V(t_*)=\delta$. Put $R_*=R(t_*)$. With the clock origin and viscosity supplied, the initial energy follows.

$$
a=2R_*^2-4\nu t_*,\qquad
E(0)=\frac{2\pi e\delta^2 R_*^6}{(2R_*^2-4\nu t_*)^2}.
$$

An exact disappearance event is richer than two snapshots. With $\delta=1/50$ the unit and double strengths both report squared radius 1 at time 0 and no detection at time 8. Their initial energies differ by a factor of four. A real instrument has finite timing precision. The exact identity alone gives no tolerance guarantee or energy price for the instrument.
