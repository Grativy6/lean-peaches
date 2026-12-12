# The line through height 22

*Christopher Daniel Pang and Hearthline · Independent CLEAN PEACHES certificate · 11 December 2026*

For every nontrivial zero $s$ of the Riemann zeta function with $|\operatorname{Im}s|\le22$, Lean proves $\operatorname{Re}s=1/2$. [Exact client](HeightClient.lean) · [Statement and proof path check](CheckHeight.lean)

The height restriction is essential to the present result. The theorem locates any zero in the range. It does not count them or prove they exist. For orientation, [Odlyzko's table](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1) lists the first two positive ordinates near 14.1347 and 21.0220. No tabulated zeros enter this argument. The mathematical range has been verified by other methods far beyond 22, including [Platt and Trudgian's rigorous interval computation](https://doi.org/10.1112/blms.12460). The project result here is a local Lean proof using the signed row and stock Mathlib.

## Why the second reading matters

The [nine-term row](HEIGHT-TEN.md) excludes all nontrivial zeros through height ten, even on the line. For higher ordinates, keep the same row and compare **two** measurements.

Suppose $s=\sigma+it$ were a zero with $1/2<\sigma<1$. The functional equation and conjugation give a second zero $u=1-\sigma+it$ at the same height. Write $r=2\sigma-1$. Then $0<r<1$. The proof keeps the exact factor $r$ through the estimates. It never assumes a minimum distance from the line.

Use the signed cumulative errors $P(k)$ from the height-ten row. Their absolute values are at most three. Each zero $z$ supplies a convergent identity

$$1=\lim_{n\to\infty}\sum_{k=1}^n P(k)\Delta^2 k^{-z}, \qquad
\Delta f(k)=f(k)-f(k+1).$$

Multiply the reading at $s$ by $4^r/[s(s+1)]$ and the reading at $u$ by $4^{-r}/[u(u+1)]$. Subtract.

## How far apart must the readings be?

Call the two multipliers $A$ and $B$. At $|t|\ge10$ the lower estimate is

$$\frac52 r \le |s(s+1)|\,|A-B|.$$

Indeed $4^r-4^{-r}\ge 2r\log4$. The change of denominator costs at most $r/4$, since $s(s+1)-u(u+1)=r(s+u+1)$ and $|u(u+1)|\ge t^2$. [Separation.lean](Separation.lean)

## How far apart can the row put them?

Each second difference integrates a power over a unit square. After the factors $s(s+1)$ and $u(u+1)$ cancel, the complex phase agrees at each point. Convexity of the hyperbolic sine gives $|X^r-X^{-r}|\le r|X-X^{-1}|$ for $X>0$ and $0\le r\le1$. With $X=4/\sqrt y$, the two scaled integrands differ by at most

$$\frac r4 |16-y|\,y^{-3}.$$

On the square for address $k$, the variable $y$ ranges from $k$ to $k+2$. The largest distance from 16 is $|16-(k+1)|+1$. The integral of $y^{-3}$ is exactly $1/[k(k+1)(k+2)]$. Thus

$$|A-B|\le r\left(\sum_{k=1}^{2048}
 \frac{|P(k)|\,(|16-(k+1)|+1)}{4k(k+1)(k+2)}
 +\frac3{4\cdot2049}\right).$$

[Real and complex power estimates](Horizontal.lean) · [Unit-square integral](HorizontalDifference.lean) · [Passage to the limit](PairedAbel.lean)

Lean checks the 2,048-term upper count **46,248,606** at scale $10^{10}$. This includes strictly upward rounding on each term. The quantity in parentheses is strictly less than $1/200$ even with the infinite tail. For $|t|\le22$ and $1/2<\sigma<1$ we have $|s(s+1)|^2\le485\cdot488<500^2$. The upper estimate would therefore give a value strictly less than $5r/2$ for a quantity that must be at least $5r/2$. The same contradiction applies however small the positive separation is. [HeightTwentyTwo.lean](HeightTwentyTwo.lean)

At a zero on the line the separation is zero, so this last comparison has no force. Reflection handles zeros to the left with precisely the gamma-factor exceptions in Mathlib.

## Replay

From the research checkout run `lake env python3 checks/replay_scale.py pairs` to compile the 18 local source files against the cached packages. The portable source kit has its own short build instructions in the front door.

## Unresolved

A proof for unbounded heights would imply the full Mathlib statement. The client proves this quantifier explicitly. The fixed row and constants here give a finite bound. No inference to all heights is made.
