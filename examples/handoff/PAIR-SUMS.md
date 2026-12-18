# What makes the hidden simplex regular?

[Chapter](README.md) · [Proof](PairSums.lean) · [Replay](MAP.md)

## Try to wreck the triangle

Take three sticks of lengths 2, 4 and 6. Put their midpoints at the corners of an equilateral triangle. Mark one end of each stick positive and the other negative.

Now make one stick twice as long by moving its ends equally far apart. Rotate another about its midpoint. What happens to the triangle of hidden possibilities?

![Three signed segments have lengths 2, 4 and 6. Their midpoints form an equilateral triangle. On the right, three cancelling pairs give ten points on a regular triangular lattice.](pair-sums.svg)

The sum of the two endpoint vectors is always twice the midpoint. **Every distance on the right stays fixed.** The panels use different scales. ABC means one pair on each axis.

The picture uses a plane. The Lean example gives each of the three sticks its own direction in a six-dimensional space. With mutually orthogonal unit vectors $e_i,f_i$ for $i=1,2,3$, take

$$
p_i^+=e_i+i f_i,\qquad p_i^-=e_i-i f_i.
$$

The within-pair distances are $2,4,6$. The pair sums are $2e_i$, all $2\sqrt 2$ apart. This proves the [earlier sufficient hypothesis](HIDDEN.md#the-theorem) of equal distances among all six marks was stronger than we needed for the hidden geometry.

## Run the proof both ways

A report gives a total count $N$ and signed balances $z_i$ on $d$ axes. A positive and a negative mark on the same axis cancel **in the report**. Their vectors in the space where we measure distances can have any sum. We keep the reporting rule fixed throughout.

For a feasible report, set $T=(N-\sum_i |z_i|)/2$. The hidden choices are the allocations $a_i$ of these $T$ cancelling pairs, with nonnegative integer entries summing to $T$. We allow every such allocation, including putting every pair on one axis.

Write $q_i=p_i^++p_i^-$ for one pair and $B_z$ for the contribution of the unpaired marks. The full vector for an allocation and the corner with every pair on axis $i$ are

$$
F_z(a)=B_z+\sum_i a_i q_i,\qquad C_i=B_z+Tq_i.
$$

When $T>0$, every allocation is a weighted average of the corners with weights $a_i/T$. The corners are themselves allocations. So the convex hull is exactly the hull of the $C_i$, even when some are redundant. Translation and positive scaling preserve affine independence. This proves the plain simplex criterion.

For regularity, take two corners.

$$
\|C_i-C_j\|=T\|q_i-q_j\|.
$$

- **Sufficient.** If every pair of distinct labels has pair-sum distance $L>0$, the corners all have distance $TL$. Equal positive distances imply affine independence in a real inner product space.
- **Necessary.** If the corners all have distance $s>0$, divide by $T$. Every pair-sum distance is $s/T$.

This concerns the full simplex on the $d$ labels. If labels collapse, a lower-dimensional regular figure could remain. With just one axis there is one allocation and no edge to measure. At $T=0$ the only allocation is zero, so even a perfect distance test tells us nothing about the pair sums. A common gap of zero collapses the corners when $d\ge 2$.

## One report tests every report

For $L>0$, testing all the corner distances in a single report with $T>0$ suffices to recover the regular lattice formula for **every** report. For two allocations of the same report,

$$
\|F_z(a)-F_z(b)\|^2=\frac{L^2}{2}\sum_i(a_i-b_i)^2.
$$

Moving one pair from one axis to another changes two entries by one, giving distance $L$. The earlier equal-mark theorem had mark gap $r$ and thus $L=\sqrt{2}\,r$. The two formulas agree.

## Even a crooked triangle keeps a complete record

Drop regularity altogether. Write $D_{ij}=\|q_i-q_j\|$ and $w_i=a_i-b_i$. Since $\sum_i w_i=0$, expanding the squared distances cancels both single-point norm terms. What remains is

$$
\|F_z(a)-F_z(b)\|^2=-\frac{1}{2}\sum_{i,j}w_i w_j D_{ij}^2.
$$

Thus two ways of assigning vectors to the same signed marks, even in different spaces, give identical distances **within every report** if and only if their labelled pair-sum distance tables agree. For the reverse direction just look at the zero-balance report containing one cancelling pair. Its corners are the pair sums themselves.

The qualification about a fixed report matters. Changing $p_i^+$ by $+v_i$ and $p_i^-$ by $-v_i$ translates every point in that report by exactly $\sum_i z_i v_i$. At zero balance every point stays put. Two different balances can move differently, so distances **between** reports can change.
