# What the meters can pay for

[Experiment](README.md) · [Moment method](moments.md) · [Exact radius calculation](radius.md)

## A formal noisy guarantee

Compare two vertical velocity readings at $x=\pm1/2,y=0$, both at time 3. Their difference is $F(3,1/4)$. The earlier total kinetic energy is taken at time 1. Let $B$ be the reference.

Suppose the two velocities differ from the reference by at most $1/400000$ each and $E_1(F)\le\pi/128+\pi/1000000$. The angular reading differs by at most $1/200000$. For $z=1/32$, successive terms of $P(z^2)$ have ratio at most $1/2048$, giving $P(z^2)\le2048/2047$. The observation gives $e^z(F+B)(3,1/4)\ge0.031244$. Applying the energy inequality to $F+B$, followed by the parallelogram identity, gives
$$
 E_1(F-B)/\pi \le 2(2/128+10^{-6})-32(0.031244)^2(2047/2048)<1/32000.
$$
[FiniteBand](FiniteBand.lean) connects this to [Work’s radius theorem](../../../total/BandMargin.lean). A maximum exists and every fastest radius at time 3 lies strictly between 1 and 3. Two worlds consistent with the same reports meet the hypotheses if each velocity error is at most $1/800000$ and each energy error at most $\pi/2000000$. Work’s separate extension includes smaller probe separations.

## A tighter question with exact energy

Take $c=2.93666449174$, probe radius ½, and require all fastest radii to lie between **1.99 and 2.01**. Now the energy reading is exact. Let $a=F(c,1/4)/B(c,1/4)$ be the normalized observed quantity and suppose $|a-1|\le\tau$.

Use $N,C,S$ from [the radius proof](radius.md). On the unit sphere, the largest normalized measurement admitting zero derivative at a specified radius is
$$
 \sqrt{N-C^2/S}.
$$
Indeed project the measuring direction off the derivative direction and normalize. This also gives the supremum on the wrong-sign hemisphere because the unprojected measuring direction has the correct sign at each of our endpoints. Therefore the limiting relative tolerance is the smaller of $1-\sqrt{N-C^2/S}$ at the two endpoints. The upper radius is limiting. At these small tolerances every feasible vector is within 0.045 of the reference by the triangle inequality through the normalized measuring vector. Each of its two distances is bounded by $\sqrt{2(1-(1-\tau)/\sqrt N)}<0.022$. This justifies testing the derivative signs as before.

[The rational control](noise.py) encloses the limiting absolute error in the difference between **0.000001318497440 and 0.000001318497441**. Smaller errors guarantee the interval. For any larger tolerance, perturb the extremizer into the wrong-sign hemisphere with strict measurement slack, then approximate by normalized finite mixtures. Use a perturbation small enough for the same single-peak argument. No claim about the exact tie is needed.

This tolerance compares true readings with **ideal** reference values. If the reported numbers may have independent errors against either world, allow for both error budgets. In the two-probe experiment with a common per-point bound $e$, a difference tolerance of $2e$ suffices against an ideal report. It is exact here because opposite velocities have opposite deviations. With $h=0.00075$, the infimum total spend for these two equally funded probes is about $2.589$ million units. The time-one energy reading is supplied separately. The price is for this particular design. In an exactly centered swirl with known antisymmetry one point determines the other and one could fund only that point.

## The reference battery fails even on the wider band

[DiskLimit](DiskLimit.lean) uses the [original passage integral](../../../Passage.lean) for radius 2 with $a=2,C=1,\nu=1/2$. The full lifetime allowance is
$$
 J_\infty=\frac{\pi}{256}(6-142e^{-4})<0.044.
$$
Even with this allowance entirely available there is no guarantee in the half-unit disk from time 2.9 onward for the [example instrument](../nine/layout/README.md) with $h=0.00075$. Each point costing $0<j\le J_\infty$ allows error $h/\sqrt j>0.0035$.

Use the positive Gaussian $C=4,a=14$. It has $E_1=\pi/128$ and unique fastest radius $\sqrt{10}$ at time 3. The reference has fastest radius 2. To check their velocity gap, put $w=2+2c\ge7.8$. On $0\le q\le1/4$, for $L\le w\le U$,
$$
 \frac{1-1/(4L)}{2U^2}\le \tfrac12\omega(1,w,q)\le\frac{1}{2L^2}.
$$
Use the same bound with factor 4 and widths shifted by 12 for the other swirl. On $[7.8,8.2],[8.2,9],[9,12]$, interval subtraction bounds the absolute gap of the half angular speeds by 0.003379, 0.002958 and 0.002742 respectively. For $w\ge12$ both are between 0 and $1/288$. Multiplying the angular-speed difference by any allowed radius gives a velocity vector gap **strictly below 0.0035** throughout the disk.

Thus the alternative can return the exact reference velocities under the allowed errors on any such collection of point checks, including a finite adaptive one, alongside the same time-one energy. This result uses a common reference work allowance. It does not claim failure for earlier observations, other radii or other noise laws.
