# How many more angles does a lattice need?

Room B · 14 December 2026 · [Two-wave example](mixed.md) · [Source trail](README.md)

**Hand derivation.** This compares exact signed point readings at one radius and time. The rank statement below was tested on 596 finite cases. The [Lean result](TwoTones.lean) covers the specific orders 2 and 4.

## Fixed set of frequencies

Choose a finite set of positive integer orders. Form a list $S$ containing both signs of each order. If the common level is known, subtract it. If the level must also be recovered, include frequency zero. Start with $N$ equally spaced readings, one at angle zero.

Let $n=|S|$ and let $r$ be the number of different residues of $S$ modulo $N$. Then **exactly $D=n-r$ additional point readings suffice and are necessary** for complete recovery on this prescribed space. The same count applies to distinguishing every nonconstant profile from a flat one with the corresponding convention on the level.

For a concrete placement take $g=2\arg(2+\eta)$, where $\eta=e^{i\pi/3}$, and use $g,2g,\ldots,Dg$. This turn is about 38.2132°. The same sequence works for every support. Extra readings beyond $D$ can be ignored.

### What the original grid keeps

Write the real wave using complex exponentials with conjugate coefficients. Taking the discrete Fourier coefficients of the grid gives one sum of coefficients per occupied residue, by the finite geometric sum. Thus its rank is $r$. Equivalently, complexifying the real sine and cosine basis gives the signed exponential basis, with the same rank. A further scalar reading increases rank by at most one. If a null vector remains, a real nonzero profile remains invisible. A nonzero constant alone cannot vanish at a point.

### Why actual point probes attain that rank

Write $z=e^{ig}$. Make a square matrix with columns labelled by $m\in S$. Its first $r$ rows are the zero-one indicators of the occupied residue classes. The remaining rows contain $z^{jm}$, one row for each $j=1,\dots,D$.

Treat the determinant as a Laurent polynomial in $z$. **Its highest power has coefficient $+1$ or $-1$.** Each indicator must take the smallest exponent in its class in any maximizing permutation. Otherwise exchanging its column with the smaller one assigned to a positive row strictly raises the exponent. Assign the remaining exponents in increasing order to the positive rows. Any inversion can be improved by swapping it. These choices leave just one maximizing permutation. If $D=0$ the matrix is a permutation matrix.

Remove the smallest power to obtain an ordinary integer polynomial $P$ with leading coefficient $\pm1$. The lattice turn gives

$$
z=\frac{2+\eta}{3-\eta}=\frac{3+5\eta}{7},\qquad \eta^2-\eta+1=0.
$$

If $P(z)=0$, multiply through by $(3-\eta)^{\deg P}$. Reduce the resulting integer expression in $\eta$ modulo 7, substituting 3 for $\eta$. The substitution respects its relation because $3^2-3+1=7$. Every term except the leading one vanishes. The remaining term is $\pm5^{\deg P}\ne0\pmod7$, a contradiction. This proves invertibility.

The construction uses PAL-M's M-RNBW-SHELL generator. In the six-probe case, all original axes and all new directions can be taken from a single norm shell $7^{2D}$. Use the six rotations of $7^D$ and the points $7^{D-j}(2+\eta)^{2j}$. Only the directions are transported to the physical circle. No second radius is required.

### A finite error bound

For orders bounded by $M$, the polynomial degree is at most $M D(D+1)$, by bounding the range of $\sum_{j=1}^D jm_j$. The nonzero cleared numerator has squared modulus a positive integer. The determinant therefore has magnitude at least $7^{-M D(D+1)/2}$. Each entry before clearing has magnitude at most one. Each cofactor has magnitude at most $(n-1)!$.

If one real harmonic has amplitude at least $A$, its positive-frequency coefficient has magnitude at least $A/2$. By the inverse matrix formula, for any allowed flat reference at least one raw reading differs from it by at least

$$
\frac{A}{2n!}\,7^{-M D(D+1)/2}.
$$

Here the grid Fourier sums are normalized by $1/N$, so no transformed reading exceeds the largest raw deviation. The inequality gives a conservative positive bound, often far too small for design. It does not establish a margin over unbounded frequencies.

## Unknown orders, testing only for flatness

Suppose at most $s\ge1$ different orders occur, without a frequency cap. Keep the six grid positions. The exact worst case requires **$2s-1$ extra readings for a known level** or **$2s$ for an unknown level**. Take successive multiples of either the lattice turn or the golden angle. This particular result needs only irrationality of the turn as a fraction of a full turn.

For necessity choose $s$ distinct multiples of six. The original grid provides just one equation. For sufficiency include angle zero and the added turns. In the exponential basis their matrix has successive powers of the distinct numbers $e^{img}$, including 1 if fitting the constant. Its first $n$ rows form an invertible Vandermonde matrix. Apply the argument separately to each possible support. Determining flatness does not require identifying which support generated a nonconstant reading. Comparing two different nonflat profiles may involve twice as many orders.

### Probe placement matters

For orders 3 and 6 against a known level, two additions suffice. The pair $g,-g$ fails, even though that symmetric choice distinguishes a single harmonic from an unknown constant. For the lattice angle one explicit invisible wave is

$$
286\sin(3t)+343\sin(6t)=\sin(3t)(286+686\cos(3t)).
$$

It vanishes at all six marks and both added points since $\cos(3g)=-143/343$. The pair $g,2g$ succeeds. This is why the choice of rays within a shell belongs on the receipt.

## Evidence and limits

[Integer checker](mixed.py) · [Test results](../EVIDENCE.md). For each set of one, two or three distinct orders through 12, the script computes raw six-point ranks, ranks with all required new readings and ranks with one fewer where applicable, with and without the constant. It uses exact arithmetic on integer pairs after scaling rows. The general determinant argument is independent of this sweep.

Room B’s lattice calculation is included here for comparison.

## Unresolved

Which designs achieve the best guaranteed separation under a fixed, finite error budget? Rank alone settles only exact identifiability.
