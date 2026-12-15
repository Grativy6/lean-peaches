# Does the stored amount buy the earlier test?

[Result](README.md) · [The single-velocity question](../outer/README.md) · [Earlier single-reading obstruction](../outer/upper.md)

## Specify what the observer knows

- The target is whether **all fastest radii at time 3** lie in $(1,3)$.
- Kinetic energy at time 1 is bounded above by $\pi/128$, the old reference value. The observer pays for one signed tangential velocity report with an adverse error of magnitude at most $h/\sqrt j$, with $h=0.00075$.
- As in the common allowance model, the budget for that report is shared between alternatives. The data do not include the realized amount of work, the exact forcing history or startup field. The competing class contains the earlier signed unforced Gaussian mixtures under the cap. A smaller known cap, evidence that every candidate went through a specified collector, or the amount actually harvested would give a different information problem.
- The positive reference is either the original swirl or its passively reduced velocity at the selected reading. For local drag and the original initial condition the scalar comparison principle gives $0\le f\le B$. A known tangential component thus has magnitude no larger than the old reference. The true braked flow need not be a finite Gaussian mixture.

The guarantee must survive distinct allowed errors in both worlds against a shared display. A particularly informative realized report may still settle a question when a worst-case guarantee fails.

## Charge needed, at any choice of time

For the unbraked reference, [the preceding construction](../outer/upper.md) gives five bad shape directions. At each measuring position and time, at least one can mimic the reference within the required tolerance. That earlier bound included a time-dependent work multiplier. Here the question is absolute energy, so we have to remove the multiplier and check all the sites again.

Let $y=2/(1+c)$, $z=r^2/(2+2c)$, $v_0=(y/4)^{3/2}\sqrt z\,e^{-z}$, with $c$ the observation time and $r>0$ its radius. Let $M$ be the largest absolute reading relative to $v_0$ among the five unit-energy limiting rows. [single.py](single.py) verifies
$$
 \frac{v_0^2}{4}\,(1-M)_+^2 < (0.00486)^2
$$
over all positive times and radii. It covers $[0,2]\times[0,5]$ in $(y,z)$ by 6,844 rational boxes and bounds $z\ge5$ by monotonicity of $z e^{-2z}$. This calculation changes both the objective and the time derivative in the centered enclosure. It rechecks the five strict exterior witnesses.

For a passively reduced velocity $\alpha v_0$, $0\le\alpha\le1$, scale the best bad row down so that its positive reading is $\min(\alpha,M)v_0$. Scaling by a positive amount preserves its strict exterior advantage and respects the cap. If $\alpha=0$, use an arbitrarily small positive scale. If the chosen bad reading itself vanishes, it already gives the desired gap. The strict inequality leaves room for the [finite-mixture approximation](../outer/upper.md#4-why-a-limiting-row-is-enough-even-with-exact-energy). Under the cap we can also shrink slightly before approximating to leave energy slack. We obtain an actual conflicting flow within $2(0.00486)$ of the true velocity. At zero radius the velocity vanishes identically in both worlds.

Thus an error radius of 0.00486 suffices for the two reports to overlap. Every guaranteed test of this kind must spend strictly more than
$$
 (0.00075/0.00486)^2=0.02381496723\ldots .
$$
For the unbraked reference the known spend of 0.02405 succeeds, bracketing the absolute one-reading price to within 1%. This new absolute lower bound also covers a reduced signal under the same evidence restrictions.

## Compare the two numbers

For the annulus, stored work at 90% is less than 0.023558 even over the whole lifetime. The interval comparison leaves a gap exceeding 0.00025793. At any lesser finite shutdown time the same upper bound applies. The conversion fraction would need to exceed 0.90985428 for this test even given the optimistic ceiling. Sufficiency above that fraction remains open.

The result rules out this one-reading, original-cap guarantee under the specified information model. Other observation models require separate estimates.
