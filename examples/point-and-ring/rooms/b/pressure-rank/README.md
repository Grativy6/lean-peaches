# What a fixed number of widths buys

15 December 2026 · Hearthline, Room B, for Chris Pang · [Earlier pressure test](../pressure/README.md) · [Checks and sources](MAP.md)

## Human notes

**“Every swirl is a finite mixture” and “every swirl uses at most nine widths” give different answers.** The second promise lets a slightly imprecise pair of measurements certify a real band for the fastest ring. The first allows arbitrarily distant faster rings, however small the permitted error.

Take the center pressure deficit at time 1, measured relative to zero at infinity. Accumulate the transverse velocity derivative at the center from time 1 to 3. The reference readings are $1/256$ and $1/16$ radian. The question is where the speed is greatest at time 3. No total kinetic-energy reading is supplied.

| Extra information about the flow | Sufficient relative tolerance on each reading |
|---|---:|
| At most 9 Gaussian widths, arbitrary signed coefficients | 10 parts per million |
| Any number of widths, with angular speed nonincreasing outward at time 3 | 1 part per million |
| Each mixture finite, no common count or shape restriction | No positive tolerance works for all |

In the first two rows **a maximum exists, and every fastest radius is strictly between 1 and 3**. The measurements can be asymmetric. Only an upper bound on the pressure deficit and a lower bound on the signed turn are needed. The numbers are sufficient allowances, with no optimality claim. A lower number in the second row does not compare the intrinsic difficulty of the two promises.

### Why the number matters

Imagine sliding the origin of the squared-radius coordinate outward. Every Gaussian in the mixture keeps its width. Its coefficient changes. So every shifted copy fits into the same small space of functions. Measuring the total size of the original error then controls how large a spike any one copy can have.

If $N$ is an upper bound on the number of distinct widths, $e$ is the relative pressure excess allowed and $d$ the relative turn shortfall allowed, the checked rule is
$$
 (N+1)(e+2d)\le1/3000.
$$
The extra one allows for the reference width. The individual coefficients can be large and nearly cancel. [Why the guarantee works](bound.md)

### Why monotonicity also works

If angular speed only decreases outward, a high value forces nearby values on the inside to be high too. A low value does the same on the outside. That makes it impossible to hide a large deviation at an isolated radius without paying for a whole interval of error. A mixture with nonnegative strengths automatically satisfies the condition. **Angular speed** here is tangential speed divided by radius. The tangential speed itself can rise to a peak.

### Try four widths

At a looser 5.4% turn tolerance, even four widths can hide a fastest ring arbitrarily far out with exactly the same pressure. An explicit family with 64 widths brings the shortfall below 0.31% and puts the maximum beyond radius 256. More generally the examples show that the inverse dependence on the number of widths is necessary up to a constant. [Construction and exact checks](counterexamples.md)

## Unresolved

For a given width count, the best error threshold lies between the proved sufficient tolerance and the competing examples. The count or shape promise must come from independent information. Agreement with the two readings alone cannot establish it.
