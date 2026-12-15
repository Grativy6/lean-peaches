# The pressure and turn identity

[Example](README.md) · [Escaping rings](escape.md) · [Verification](MAP.md)

## One continuous record

Take $q=r^2$, viscosity $1/2$, $K_a(t,q)=e^{-q/(a+2t)}/(a+2t)^2$, $B=K_2$ and $F=\sum c_iK_{a_i}$ with $a_i>0$ and real $c_i$. Use Work's [velocity and pressure](../../../total/Coaxial.lean). Normalize the pressure at infinity to zero. Write
$$
 Q_s(F,G)=\tfrac12\int_0^\infty F(s,q)G(s,q)\,dq,\quad
 D_s(F)=Q_s(F,F)=-p_F(s,0),\quad I_{ab}(F)=\int_a^b F(t,0)\,dt .
$$
The pressure convention matters since adding a function of time to pressure preserves the momentum equations. The quantity $F(t,0)$ is $\partial_x v_y(t,0,0)$, also the limit of the angular speed of a tracer as its radius tends to zero. $I$ is a signed unwrapped angle in radians. We do not ascribe a trajectory angle to the stationary center.

Set $u=2+2s$, $v=a+2s$, $m=1+2s=s+u/2$. Direct integration gives
$$
 Q_s(B,K_a)=\frac1{2uv(u+v)},\qquad
 I_{sb}(K_a)=\frac{b-s}{(a+2s)(a+2b)}.
$$
At $b=m$ the two have precisely the same denominators apart from a scale, so
$$
 Q_s(B,F)=I_{sm}(F)/u^2,\qquad
 D_s(F-B)=D_s(F)+D_s(B)-2I_{sm}(F)/u^2 .
$$
Here $D_s(B)=1/(4u^3)$ and $I_{sm}(B)=1/(4u)$. [PressureNorm](../../../total/PressureNorm.lean) checks the pressure integral against the original pressure, and [Accumulation](../../../total/Accumulation.lean) checks the cross term.

## What follows on the reference report

Equal deficits and equal signed turns force zero squared distance. The profiles at $s$ agree by continuity. The [zero-energy transport theorem](../../../total/AlignedAxis.lean) identifies the velocity at every nonnegative time, even before $s$. In fact only an upper bound $D_s(F)\le D_s(B)$ is needed with the exact matching turn.

Nonnegativity of $D_s(F\pm B)$ gives $|I_{sm}(F)|\le I_{sm}(B)\le1/8$ under that same pressure bound. Thus agreement in sine suffices, or even the signed angle modulo a full turn. Agreement in cosine gives equality up to sign. This retains the peak predicate. Both $B$ and $-B$ have that pressure and cosine, so the direction is genuinely ambiguous. [PressureTurn](../../../total/PressureTurn.lean)

For one interval starting at $s$, any other endpoint $b\ge0$ fails. Use
$$
 H=(1+2s)(1+2b)K_1-(2+2s)(2+2b)K_2,\qquad
 I_{st}(H)=\frac{2(t-s)(b-t)}{(1+2t)(2+2t)} .
$$
It vanishes at $b$ and is nonzero at $m$. The alternative $F=B-2Q_s(B,H)H/D_s(H)$ therefore has the same turn to $b$, the same pressure deficit and a nonzero derivative of signed tangential speed at time 3 and radius 2. This excludes a maximum there, including the zero-speed case. [OtherEnd](OtherEnd.lean)

## Readings as edges

Place one undirected edge between $a$ and $b$ for each available signed integral $I_{ab}$, retaining its original orientation for arithmetic. Every path from $s$ to $m$ recovers $I_{sm}$ by telescoping. Consecutive endpoint equality is used only to add the same physical integrand across the same clock. Coincident times from incompatible quantities would not justify that addition. [TurnGraph](TurnGraph.lean) proves the path rule.

**Converse by hand.** With one exact center-pressure deficit, finitely many signed turn readings and no additional global constraints, that path is also necessary for a guarantee about the peak at the reference report. The following argument permits additional exact velocity samples, even on complete circles at arbitrary nonnegative times.

For an added component of variable initial width $x\in(1,2)$ let $h_t(x)=1/(2(x+2t))$. Its response to $I_{ab}$ is $h_a-h_b$. Distinct $h_t$ are independent by their distinct simple poles. An edge combination has coefficient sum zero within each connected component. Therefore $h_s-h_m$ belongs to the measured span exactly when the endpoints are connected. Equivalently, if disconnected, assign a constant to each component, with different constants on those of $s$ and $m$. Endpoint differences annihilate every measured edge and separate the desired one.

Additional ordinary velocity data cannot supply the missing simple poles. At positive squared radius $q$ their rows are proportional to $(x+2t)^{-2}e^{-q/(x+2t)}$, independent of the rational group by the [exponential independence argument](../axis/finite.md#2-the-rows-are-independent-on-any-open-width-interval-inside-12). A center velocity is zero. Instantaneous center derivatives contribute double poles only. These do not close a gap in the simple-pole rows. If desired, the same independence holds on any smaller open interval of positive widths.

One can choose a finite signed mixture $H$ invisible to the linear measurements with $I_{sm}(H)\ne0$ and a nonzero radial velocity derivative at $(3,2)$. The derivative brings a factor $1-8/(x+6)$ in addition to the ordinary velocity row at $q=4$. It is independent of the measured rows. To see existence, take independent rows including the two requested changes. Their evaluation columns span the entire finite coordinate space, or some nonzero row combination would vanish on the whole width interval. Solve on a basis of columns. The pressure adjustment in the preceding paragraph now gives a counterexample. [A stronger construction](escape.md) can move the fastest radius out of every fixed band.

## A concrete missing edge

At $s=1$ use the reference $B$ and the signed combination
$$
 F=(-45K_1+175K_2-108K_4)/49.
$$
They agree on the pressure and turns over $[1,5/2]$ and $[3/2,3]$. Their turns on $[3/2,5/2]$ differ. The derivative of signed speed at radius 2 and time 3 in the second flow is
$$
 \frac1{49}\left(\frac{45}{343}e^{-4/7}-\frac{216}{1000}e^{-2/5}\right)<0.
$$
This checks the change of answer without a numerical search. The [Lean client](Overlap.lean) uses the actual PEACHES statements for the open question and its repair. [The arithmetic control](check.py) compares graph connectivity against rational rank across all 1,024 simple graphs on the five test times.

## Several pressure readings

A sufficient extension also follows directly. For any candidate other than the reference, each exact pressure match at $s$ forces $I_{sm}(F-B)<0$ by the squared-distance identity. If the residual endpoint potential is $A(t)=\tfrac12\sum d_i/(a_i+2t)$ for $F-B=\sum d_iK_{a_i}$, this means $A(s)<A(m)$. Collapse the components connected by matching turns, then draw directed edges from each pressure time to its matching endpoint. A directed cycle makes all these strict increases impossible, forcing the reference. This is a sufficient test. No converse for arbitrary collections of pressure times is claimed here.
