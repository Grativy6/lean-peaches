# The missing triangle

[Chapter](README.md) · [Proof](Diagonal.lean) · [Replay](MAP.md)

**One mark always comes back. Two can hide a triangle.** Each dot below is a different original matrix sum compatible with the report above it. Repeats are allowed. We count unordered batches.

![One mark with net +X has one possible source, two with net zero have three, and seventeen with net +X have 45 in a nine-row triangle.](triangle.svg)

Save [diagonal.html](diagonal.html) with GitHub’s download button and open it offline. Try **One pair**, then **17 marks**. Move between dots. The erased diagonal changes. The surviving report stays put.

## Where the six marks come from

Start with [the twelve fixed arrows](https://github.com/Grativy6/lean-peaches/blob/81a29e8c8c062880c5d011b19516acba5fa3da5a/examples/solids/Solids.lean). Choose one vector from each opposite pair, with $t=\varphi=(1+\sqrt{5})/2$.

$$
(0,1,\pm t),\qquad(\pm t,0,1),\qquad(1,\pm t,0).
$$

Taking $M=uu^\top$ already identifies $u$ with $-u$. **A mark here is an unoriented line.** The choice of which end was originally occupied is gone before the test begins.

For distinct lines, $\lVert u\rVert^2=1+t^2$ and $(u\cdot v)^2=t^2$. So the six matrices form a regular 5-simplex under Frobenius distance.

$$
\lVert uu^\top-vv^\top\rVert_F^2
=2(1+t^2)^2-2t^2=8t^2.
$$

Erase the diagonal. The matrix is symmetric, so keep one copy of each surviving entry and divide by $t$.

$$
P(M)=(yz,zx,xy)/t=(p,q,r).
$$

These six reports are exactly the vertices $\pm e_1,\pm e_2,\pm e_3$ of a regular octahedron. On one mark the diagonal can be filled back in.

$$
\operatorname{diag} M=(t^2q^2+r^2,\ t^2r^2+p^2,\ t^2p^2+q^2).
$$

That takes us from five affine dimensions to three with all six marks still distinguishable. The inverse uses squares. An affine inverse would have to send the common midpoint of all three opposite octahedral pairs to three different midpoints in the simplex.

## The exact cost of adding first

Let $x_i,y_i$ count positive and negative marks in each of $d$ opposite pairs. The reader keeps the total $N$ and the signed balances $z_i=x_i-y_i$. Every compatible batch has exactly

$$
T=\frac{N-\sum_i |z_i|}{2}
$$

cancelling pairs. A negative or nonintegral $T$ rules the report out. For $d\ge1$ and an admissible $T$, choose nonnegative integers $a_i$ summing to $T$. Recover the counts by

$$
x_i=\max(z_i,0)+a_i,\qquad y_i=\max(-z_i,0)+a_i.
$$

Conversely $a_i=\min(x_i,y_i)$. This bijection and stars and bars give the exact count and minimum extra fixed-width label for a reader who already knows the report.

$$
K=\binom{T+d-1}{T},\qquad b_{\min}=\lceil\log_2 K\rceil.
$$

In the three-axis construction, [affine independence](HistorySimplex.lean) makes every such allocation a distinct **full matrix sum** at fixed size. The only uncertainty left is how to allocate the cancelling pairs. Order, original arrow orientation, identity and permission are outside this count.

## Why the dots really form a triangle

Let $S(a)$ denote a compatible full sum and $\delta=a-b$ for two allocations with the same report. The off-diagonal entries of $S(a)-S(b)$ vanish. Its diagonal is

$$
2(t^2\delta_2+\delta_3,\ t^2\delta_3+\delta_1,\ t^2\delta_1+\delta_2).
$$

Using $\sum_i\delta_i=0$ and $t^2=t+1$ gives the distance law proved in `Diagonal.triangle`.

$$
\boxed{\lVert S(a)-S(b)\rVert_F^2=8t^2\sum_i(a_i-b_i)^2}
$$

So each move of a pair from one axis to another has length $4\varphi$. For $T=1$ the three points form an equilateral triangle. For seventeen marks and net $+X$, the eight pairs give $1+2+\cdots+9=45$ distinct points. Five more bits distinguish only 32. Six suffice.

A handoff question for the next reader — **can I still add these records before I decode them?**

## One more axis

[**Simplices all the way up?**](HIDDEN.md) proves the metric for every number of axes and shows where the original 45 points sit in the 165-point tetrahedron.
