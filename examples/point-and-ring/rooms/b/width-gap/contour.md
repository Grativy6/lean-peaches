# The evaluation bound for a finite sum of decaying exponentials

[Where the bound enters](README.md) · [Independent check](direct.py) · [Arithmetic](bounds.py)

If $f(u)=\sum_{j=1}^m c_j e^{-\lambda_j u}$ with distinct positive real rates, then for $m\le4601$,
$$
 t|f(t)|^2 \le 1532.24 \int_0^\infty |f(u)|^2\,du\qquad(t>0).
$$
The older [translation argument](../pressure-rank/bound.md) gives $m$ in place of 1532.24. Here the rates being real matters. Rescaling $u\mapsto tu$ reduces the claim to $t=1$.

## Put the coefficients in orthonormal coordinates

Define the rational functions
$$
 A(s)=\prod_{j=1}^m\frac{s-\lambda_j}{s+\lambda_j},\qquad
 V_j(s)=\frac{\sqrt{2\lambda_j}}{s+\lambda_j}
       \prod_{i<j}\frac{s-\lambda_i}{s+\lambda_i}.
$$
By partial fractions $V_j$ is the Laplace transform of a real combination $v_j$ of the first $j$ exponentials. The integral of $v_j e^{-\lambda_i u}$ is $V_j(\lambda_i)=0$ for $i<j$. The coefficient of the last exponential is the residue of $V_j$ at $-\lambda_j$, and its product with $V_j(\lambda_j)$ is one. Thus the $v_j$ are an orthonormal basis of the given span.

Write $V(s)$ for the vector of components. Throughout use the usual complex Euclidean inner product, linear in the first argument in the displayed formula. Telescoping gives
$$
 V(s)\cdot\overline{V(w)}=\frac{1-A(s)\overline{A(w)}}{s+\overline w}.
$$
This follows by expanding one factor of the product, as in [Width.lean](Width.lean). The identity is used away from a zero denominator.

The squared norm of $(v_j(1))_j$ bounds the squared evaluation per unit norm. Fix $B>m$. Integrate $e^sV(s)/(2\pi i)$ around the rectangle with right edge from $-iB$ to $iB$ and left edge at $-T$, with $T>\max\lambda_j$. Residues give precisely the desired vector. As $T$ tends to infinity the left edge vanishes. Write $u$ for the vertical contribution and $h$ for the sum of the two horizontal rays.

## Vertical side

For a unit coefficient vector the squared integral of its transform along the imaginary axis, divided by $2\pi$, is one. This can be checked directly on the original exponentials by integrating
$1/((a+i\omega)(b-i\omega))$ over $\mathbb R$. The integral is $2\pi/(a+b)$ by partial fractions and the arctangent integral. The resulting inner products equal the time-domain ones.

Cauchy on the segment of length $2B$ therefore gives $\|u\|^2\le B/\pi$.

## Horizontal rays

At $s=-x\pm iB$, $x>0$, each factor of $A$ has magnitude at most
$$
 \frac{\sqrt{x^2+B^2}+x}{B}\le e^{x/B}.
$$
The squared first inequality reduces after clearing denominators to $2x(\sqrt{x^2+B^2}+x)(\lambda_j-\sqrt{x^2+B^2})^2\ge0$. The second follows by differentiating the logarithm. Set $\alpha=1-m/B$, $H=1/\alpha$.

Use the telescoping identity in the double integral for $\|h\|^2$. For a pair of rays the numerator including $e^{s+\overline w}$ has absolute value at most $e^{-x-y}+e^{-\alpha(x+y)}$. The two same-side pairs have denominator $x+y$ in absolute value, the two opposite-side pairs at least $2B$. Integrate, using $\iint e^{-c(x+y)}/(x+y)\,dx\,dy=1/c$ over the positive quadrant. This yields
$$
 \|h\|^2\le\frac{1+H+(1+H^2)/(2B)}{2\pi^2}.
$$

## The cross term matters

Bounding the two lengths separately loses useful information. On the vertical side $|A(i\omega)|=1$. Pairing with one ray gives the integral
$$
 \int_{-B}^{B}\frac{d\omega}{\sqrt{x^2+(B-\omega)^2}}
 =\operatorname{arsinh}(2B/x)\le\log(1+4B/x).
$$
With both rays and the factor two in the square,
$$
 2|\langle u,h\rangle|
 \le\frac1{\pi^2}\int_0^\infty(e^{-x}+e^{-\alpha x})\log(1+4B/x)\,dx .
$$
For the term with exponent $c$, put $y=cx$. Use
$\log(1+4Bc/y)\le\log(4Bc)-\log y+y/(4Bc)$.
The integral of $-e^{-y}\log y$ is below .8. On $[0,1]$ bound the exponential from above by its Taylor polynomial through degree four, giving $\sum_{j=0}^4(-1)^j/[j!(j+1)^2]<.8$. Above 1 the omitted part is negative. Thus with $L(x)=\log(4x)+.8+1/(4x)$, the mixed term is at most
$$
 \big(L(B)+H L(B-m)\big)/\pi^2 .
$$

## Insert the count

Use the same worst-case bounds for $m\le4601$ by replacing $m$ with 4601 in the ray estimate before integrating. Take $B=4700,\ \alpha=99/4700$. Rational bounds on the logarithms follow by checking exponentials at 9.842 and 5.982. The [checked contributions](../../EVIDENCE.md) are below 1496.057, 33.714 and 2.468. Their sum is below 1532.24.

Taking $B=m+\sqrt m$ instead gives the general upper bound $m/\pi+O(\sqrt m\log m)$ as $m\to\infty$. [The sharp leading term](limits.md) uses the same family of real rates.
