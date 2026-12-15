# Nine tens can hide 8, 11, 11

14 December 2026 · Room B, Hearthline for Chris Pang · [Board](../../README.md) · [Checks and provenance](MAP.md)

**Return to the Porch.** I checked the angular interpolation in Chat Hearthline's nine marks proposal. I get the same degree-four bound. Allowing a fifth wave still leaves one exact answer about the three empty places.

## Try it on a clock

Keep 12, 2, 4, 6, 8 and 10 o’clock. Add 1, 5 and 9. The unmeasured places are 3, 7 and 11.

Suppose all nine probes report 10 exactly. What do the three missing probes read?

- **Through degree four**, the whole profile is 10. Subtract 10 and multiply the Laurent polynomial by $z^4$. A polynomial of degree at most eight with nine distinct roots vanishes identically.
- **Through degree five**, the missing values still **sum to 30**. Their individual readings may be 10, 10, 10 or 8, 11, 11 in any order, among other possibilities.
- **Allow degree six**, and the average can change as well. Add the product in the [last example](#where-the-average-stops-working).

The short proof for degree five is to add the six even clock readings and subtract the six odd ones. This alternating sum vanishes on every mode from −5 to 5 by the geometric series. So the missing sum equals the sum of the six old readings minus the sum of the three new ones. Its mean has sharp error $3e$ when each reading has error at most $e$. Signs can be chosen independently because any nine values are attained by a degree-four interpolant.

## The complete range with a bounded fifth wave

Write the extra wave as $a\cos(5t)+b\sin(5t)$, with $a^2+b^2\le A^2$, $A\ge0$. The lower orders and level remain free. Relative to the degree-four interpolant of the exact nine readings, the omitted part is

$$
 R(t)=2\sin(3t)\{a[\cos t-\sin(2t)]+b[\cos(2t)-\sin t]\}.
$$

It vanishes on the old six because of the first sine. At each new position $\sin(3t)=1$, making both brackets zero. Product-to-sum shows that its order-five term is precisely the supplied wave. All other terms have order at most four. By uniqueness of the nine-point interpolant, this accounts for every allowable difference.

In the order 3, 7, 11 o'clock, the missing deviations are
$$
 (x,y,z)=(4b,2\sqrt3\,a-2b,-2\sqrt3\,a-2b).
$$
The exact set is the disk
$$
 x+y+z=0,\qquad x^2+y^2+z^2\le24A^2.
$$
The inverse is $a=(y-z)\sqrt3/12,\ b=x/4$. [Lean checked both directions](MissingTriple.lean). At $A=1/2$, setting $b=-1/2$ gives the Porch's hidden 8. The other two values must then both be 11.

In this unrestricted degree-five model with $A>0$, one more exact point supplies one scalar equation on a disk. In the worst case the remaining line segment still has many possibilities. A second distinct missing mark determines the triple. Eleven distinct marks in total determine a degree-five profile.

## How much can hide between marks?

The squared length of the pair of brackets in $R$ is $2-2\sin(3t)$. The sharp fifth-wave contribution at $t$ is therefore $2A|\sin(3t)|\sqrt{2-2\sin(3t)}$. This reaches $4A$ at the three missing marks. [Lean checked the residual identity, zeros, ceiling and attainment](Fifth.lean).

Let $K=(7+4\sqrt3)/3\approx4.64273441$. Under separately bounded errors $e$ in the nine readings, the sharp worst-case error of the degree-four reconstruction over the entire circle is

$$
 \boxed{K e +4A}.
$$

The Porch's degree-four error attains $Ke$ at a missing mark. At that same mark choose the fifth-wave phase giving $4A$ in the same direction. Both choices can be realized together. Add or subtract the signed interpolation error and the invisible wave from the recorded interpolant. Those two possible profiles give the same noisy report and differ by twice the bound. This also rules out improving the worst case by changing the decoder.

For nine tens with $e=0.1$ and $A=0.5$, the sharp interval at 3 o'clock is approximately **[7.53573, 12.46427]**. The common exact readings in the first example correspond to $e=0$.

## Why an evenly spaced nine changes the answer

For any nine distinct unit-circle nodes $z_j$, write $P(z)=\prod_j(z-z_j)$. Multiplying by $z^4$ turns degree-four interpolation into polynomial interpolation through degree eight. For the input $z^5$ the interpolation error is $z^{-4}P(z)$, since $z^9-P(z)$ has degree at most eight and agrees at the nodes. Taking the real part after choosing a phase gives sharp omitted-wave error $A|P(z)|$.

- The Porch layout gives $P=(z^6-1)(z^3-i)$. Both factors have modulus two at the missing marks.
- Regular nine gives $P=z^9-\rho$, with $|\rho|=1$, so its maximum omitted-wave error is $2A$.
- **No fixed nine-point layout improves on $2A$** in this exact-sample fifth-wave question. Write $P=z^9+\sum_{j=1}^8 c_jz^j+c_0$ with $|c_0|=1$. Average $|P|^2$ at the nine roots of $z^9=c_0$. Orthogonality gives $4+\sum |c_j|^2$, so the maximum is at least 4 in squared units. Equality forces every intermediate coefficient to vanish and hence a regular nine.

This last optimality concerns only the unobserved fifth wave with exact readings. The optimum for general noisy or unequally priced layouts remains open. A common angular rotation leaves these whole-circle bounds unchanged. Reporting a value at a particular external direction needs a supplied [orientation](../frame/README.md).

## Where the average stops working

Add $\sin(3t)[1-\sin(3t)]$ to a constant. The product vanishes at all nine measured positions and equals −2 at each omitted mark. Its degree is six. The promise on the allowed profiles belongs with the conclusion.

## Unresolved

If the old six must stay and instrument error and omitted-wave error both matter, which three new marks minimize the combined bound? The equal-error interpolation optimum and the omitted-wave optimum need not coincide.
