# How many digits does a large row force?

[Overview](README.md) · [Proof map](MAP.md)

Let $S(n,k)=\sum_{i=0}^k\binom ni$. An extra bit is needed exactly when $n>k$ and $S(n,k)$ is a power of two. At $n\le k$ there is no overflow case to name.

## Fitting a square

Write $k=2m>0$, $x=2n-k+3$. The earlier centered polynomial satisfies $P_k(x)=2^k k!\,S(n,k)$. It is monic with integer coefficients. Use descending coefficient order starting at zero. Take $D=4^m$.

Fit a polynomial $H$ of degree m and leading term $Dx^m$ so that

$$R=D^2P_k-H^2$$

has degree less than m. To see that this can be done integrally, let $c_i$ denote the coefficients of $P_k$. Starting with $u_0=1$, set

$$2u_i=4^i c_i-\sum_{j=1}^{i-1}u_j u_{i-j},\qquad H_i=4^{m-i}u_i \quad(1\le i\le m).$$

At each step the right side is divisible by four. All positive-index terms already computed are even. The convolution therefore matches every coefficient through index m, with $H_0=D$.

The residual cannot be identically zero. At n = 0 and 1 the counts are 1 and 2. An exact square at both inputs would give nonzero integers whose squared ratio is two. Elementary infinite descent excludes that. Look for the first nonzero residual coefficient in descending degree. Its sign decides which digit to demand.

## The floor and the gap

Write M and A for the sums of the absolute coefficients of H and R. To ask for d bits take

$$x\ge 2M+2A+2^d A.$$

For such x the first nonzero residual term fixes the sign, $H(x)\ge x^m$ and $|R(x)|\le A x^{m-1}$. The bound on each tail follows by factoring out one fewer power of x than its head. Thus $2^d|R(x)|\le H(x)$.

At a hit $S=2^b$ put $B=D^2 2^k k!$, $Y=2^d H(x)$ and $N=B2^b 2^{2d}$. Then $0<|N-Y^2|\le Y$. The floor of $\sqrt N$ is Y for a positive residual, or $Y-1$ for a negative one. Indeed the two adjacent squares are $(Y-1)^2$ and $(Y+1)^2$ and Y is positive. The final d digits are therefore all zeros or all ones, respectively.

If $b=j+2s$, $j=0$ or 1, read precisely the d binary digits after fractional place s in $\sqrt{B2^j}$. This is the integer floor convention at dyadic values. If $B2^j$ is a square, so is N. A *different* positive integer square is more than Y away from $Y^2$. Thus this entire parity is excluded once the size condition holds. This matters at k = 2, where the second root is 16. It would otherwise supply arbitrarily many zeros. The screened proof keeps the two genuine hits 5 and 90 below $2^{1024}$.

## From digits to intervals

An elementary induction gives $S(n,k)\le(n+1)^k$. Hence $n<2^u$ implies $s\le mu$ at a hit. A prefix with $mu+d$ fractional digits covers all requested starts. The code tests overlapping windows, including those across storage boundaries. Each successive AND with a shifted copy doubles the covered length. For zeros the complement is confined to the fractional prefix. For ones the whole word can be tested since any extra matches would only weaken an exclusion.

With d = 64, the initial scans cover $n<2^{200}$ at 18 and $n<2^{216}$ at 20. Both use the earlier checked scan for rows above halfway. In the rest of each interval the sign is negative. Lean checks each word y by the two inequalities $y^2\le N<(y+1)^2$ for its own input, then checks the entire repeated-bit mask. The approximation routine is free to be wrong, but those checks must pass. The prefixes have no run of 64 ones. At 20 with even b there is a unique 32-bit match at low-end position 147,848,581 in the finite word. Its start from the binary point is $335544384-147848581-32=187695771$. One more digit eliminates it.

## What would close the unbounded case?

For a fixed m let C be the binary length of $2M+3A+2m$. When $\lfloor\log_2 n\rfloor\ge C$, set $d=\lfloor\log_2 n\rfloor-C$. This pays the size inequality, and $s\le m(d+C+1)$. The theorem **stop_if** needs only the absence of such long blocks on nonsquare streams for all d from some explicit point onward. The current proofs establish this implication. The required absence on the infinite tails has not been established.
