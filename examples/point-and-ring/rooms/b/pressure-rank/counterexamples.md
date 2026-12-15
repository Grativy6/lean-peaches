# How the tolerance must depend on width count

[Summary](README.md) · [Positive bound](bound.md) · Exact arithmetic

## A narrower ring from the same number of terms

Use an odd integer $n=2m+1$. Set $y=e^{-x}$ and define the polynomial
$$
 T_n(y)=\frac{2y}{n}\left[1+2\sum_{k=1}^m\cos(2k\theta)\right],
 \qquad \sin\theta=2y-1,\quad -\pi/2\le\theta\le\pi/2 .
$$
Because $\cos(2\theta)=-1+8y-8y^2$, the cosine recurrence gives a polynomial of degree $n$ with zero constant. Thus $f_n(x)=T_n(e^{-x})$ is a signed sum of at most $n$ exponentials. It has $f_n(\log 2)=1$ and $|f_n|\le2$.

Write $D_m(2\theta)$ for the bracket in the formula, the Dirichlet kernel. Its square is even. Substitution and orthogonality give
$$
 \begin{aligned}
 J_n=\int_0^\infty f_n(x)^2dx
 &=\frac1{n^2}\int_{-\pi/2}^{\pi/2}\cos\theta\, D_m(2\theta)^2\,d\theta\\
 &\le\frac{\pi}{n}.
 \end{aligned}
$$
For a pencil check, $D_m(2\theta)^2=n+2\sum_{k=1}^{n-1}(n-k)\cos(2k\theta)$. Integrating after multiplying by $\cos\theta$ gives
$$
 J_n=\frac{2n+4\sum_{k=1}^{n-1}(-1)^{k-1}(n-k)/(4k^2-1)}{n^2}.
$$
The pointwise ratio at $x=\log2$ is at least $n\log(2)/\pi$. Thus the linear dependence on count in the [pointwise upper bound](bound.md) cannot be replaced by a sublinear one, even for exponential sums.

## Keep the same time-one pressure

Take $L^2>6n$. Prescribe the added angular speed at time 3 by
$$
 H(3,q)=\frac1{32L}f_n(q/L^2).
$$
For $T_n(y)=\sum_{j=1}^n b_j y^j$, use initial width $a_j=L^2/j-6$ and signed strength $C_j=b_j(L^2/j)^2/(32L)$. All widths are positive. Put
$$
 c=Q_1(B,H)/D_1(B),\quad d=D_1(H)/D_1(B),\quad
 F=\frac{B+H}{\sqrt{1+2c+d}}
$$
with $D,Q$ from [the pressure identity](../pressure/argument.md). For sufficiently large $L$ this defines a mixture with at most $n+1$ widths. It has the exact reference center pressure at 1, and the ratio of its turn to the reference turn on $[1,3]$ is $(1+c)/\sqrt{1+2c+d}$.

For fixed $n$, as $L\to\infty$ the first-time widths are $L^2/j-4$. In the pressure pairing formula the mixed term with $B$ tends to zero and
$$
 d\ \longrightarrow\ \tfrac18\sum_{i,j}\frac{b_i b_j}{i+j}=J_n/8.
$$
This uses only a finite sum. Hence the limiting relative turn shortfall is
$$
 1-\frac1{\sqrt{1+J_n/8}}<J_n/16\le\pi/(16n).
$$
The strict inequality leaves room to take $L$ finite but as large as needed.

At time 3 and $r\le L/16$, before normalization the absolute speed is at most
$$
 1/(32\sqrt{\exp(1)})+1/256<0.023.
$$
At $r=L\sqrt{\log2}$, the pulse alone contributes $\sqrt{\log2}/32>0.025$ with the reference sign. The common normalization preserves this strict comparison. All fastest radii exceed $L/16$.

## What this rules out

A model allowing $n+1$ widths cannot guarantee *any* finite outer bound at relative turn tolerance $\pi/(16n)$, even with the center pressure exact. The positive result allows $1/(6000(n+2))$ when pressure is exact. For large caps the true threshold thus has order inverse in the cap. This does not identify the best constant. For intermediate integer counts take the largest odd $n$ with $n+1$ at most the count.

These counterexamples do not assume monotone angular speed. Nor do they preserve a separate kinetic-energy bound. Both matter.

## Four widths on paper

Use $n=3$. Then $T_3(y)=\frac23(-y+16y^2-16y^3)$ and $J_3=14/15$. With the reference added, the limiting turn shortfall is $1-\sqrt{60/67}<0.054$. The physical choices $L=256$ and $L=4096$ give all fastest radii above 16 and 256 respectively while meeting the same 5.4% tolerance.

[The replay](check.py) regenerates each polynomial by integer recurrence, evaluates the pressure by the rational Gaussian formula and independently checks the squared integral. It uses exact fractions to decide all inequalities before rounding the displayed turn shortfalls.
