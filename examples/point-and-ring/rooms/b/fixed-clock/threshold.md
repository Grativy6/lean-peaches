# A turn that starts later

[Example](README.md) · [All timings](classification.md) · [Replay](MAP.md)

## What saturates the pressure bound?

Write $q=r^2$ and use the [original signed mixtures](../../../total/Coaxial.lean)
$$
 F(t,q)=\sum_j c_j G_{a_j}(t,q),\qquad
 G_a(t,q)=\frac{\exp[-q/(a+2t)]}{(a+2t)^2},\quad a>0.
$$
The velocity is $(-y_{\rm plane},x_{\rm plane})F$. Signed speed at time 3 is $V_F(r)=rF(3,r^2)$. Pressure at $s$ and the signed center turn from $s+x$ to $s+y$ are
$$
 P_s(F)=\tfrac12\int_0^\infty F(s,q)^2\,dq,\qquad
 T(F)=\int_{s+x}^{s+y} F(t,0)\,dt .
$$
For this calculation take $s\ge0$ and $0\le x<y$. Put $E_h(q)=\exp[-q/(2h)]$ for $h>0$, $E_0=0$. In the inner product $\langle f,g\rangle=\frac12\int_0^\infty fg\,dq$, set
$$
 K=E_y-E_x,\qquad J=\|K\|^2=\frac{(y-x)^2}{2(x+y)}.
$$
Indeed $\langle E_x,E_y\rangle=xy/(x+y)$, and direct integration on each Gaussian gives $T(F)=\langle F(s,\cdot),K\rangle$. Thus $T(F)^2\le JP_s(F)$, with the exact accounting identity
$$
 \|F(s,\cdot)-kK\|^2=P_s(F)-2kT(F)+k^2J .
$$
[Delayed.lean](Delayed.lean) proves the inequality for $0<x<y$, including the case when the optimal kernel cannot be realized at the specified time. For $s<x<y$ it also proves the exact residual identity, realizes the kernel by two Gaussian terms and proves recovery.

Take $x=21/16,\ y=77/16$. Then $y-x=7/2,\ x+y=49/8,\ J=1$. The bounds $P_s\le1/256,\ T\ge1/16$ force zero residual with $k=1/16$, and hence both readings are equalities. This is also the solution for exact displayed values. The only possible starting terms are

| Starting width | Strength |
|---|---:|
| $77/8-2s$ | $5929/1024$ |
| $21/8-2s$ | $-441/1024$ |

These two work exactly for $0\le s<21/16$. At or beyond that endpoint the second width is inadmissible. Distinct exponential rates on a time slice are linearly independent, as one sees by removing the slowest decay successively at infinity.

## Read the peak without scanning radii

Set
$$
 u=x+3-s,\quad v=y+3-s,\quad
 A=(y/v)^2/16,\quad z=(xv/(yu))^2,\quad w=1/(2u)-1/(2v).
$$
Then $3<u<v<9,\ w>0,\ 0<z<1$, and
$$
 F(3,q)=A e^{-q/(2v)}(1-z e^{-wq}).
$$
For $q>0$ this is positive. The speed vanishes at zero and tends to zero at infinity. A positive maximum exists. Differentiating $qF(3,q)^2$ at a maximum shows
$$
 q>v,\qquad (1-v/q)(e^{wq}-z)=2vwz .
$$
The left side increases strictly on $q>v$. This gives uniqueness and an exact comparison at any trial mark above $v$. [DelayedPeak.lean](DelayedPeak.lean) checks existence, the stationary equation, strict monotonicity and the comparison. [Opposite.lean](Opposite.lean) substitutes the two actual histories, proves both logs attainable and gives opposite band verdicts for **every** compatible mixture. The two starting widths are consequences of the exact readings. No width cap is assumed here.

## A single crossing for all consistent shifts

The signed derivative has the sign of
$$
 S(q)=1-q/v+z e^{-wq}(q/u-1).
$$
At radius 3 the peak lies farther out exactly when
$$
 L(s)=\frac{x^2v^3}{y^2u^3}\frac{9-u}{9-v}e^{-9w}>1.
$$
Equivalently $S(9)>0$. The opposite inequality puts the peak inside since $v>3$.

Let $a=(9-u)/u,\ b=(9-v)/v$. Differentiation gives
$$
 \frac{d}{ds}\log L(s)=(1/u-1/v)
 \left(2-\frac{a+b}{2}-\frac1{ab}\right).
$$
We have $a/b=1+9(v-u)/(u(9-v))>4$ since $v-u=7/2$ and $u(9-v)\le(11/4)^2$. Thus $(a+b)/2\ge5\sqrt{ab}/4$. For $t=\sqrt{ab}>0$, the arithmetic-geometric mean bound on $5t/8,5t/8,1/t^2$ gives $5t/4+1/t^2\ge3(25/64)^{1/3}>2$. Therefore $L$ is strictly decreasing.

The two checked signs and continuity give exactly one crossing. [Outward arithmetic](bounds.py) places it in $(0.213120351700,0.213120351701)$. [Independent decimal calculation](direct.py) uses the physical Gaussian derivative directly. The exact solution lies beyond radius 3 before the crossing, exactly at 3 there and inside the band afterwards through the open consistency limit. The proof of uniqueness in the clock variable is a hand argument.
