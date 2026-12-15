# Did the time change, or did the numbers change too?

[Three slips](README.md) · [Reference-relative test](graph.md) · [Rational controls](clock.py)

A corrected clock can mean two different things. A lab might compare a reading with the reference evaluated at its corrected time. Or it might have kept the original numerical readings and only later learned their actual times. The distinction changes the answer.

## Recompute the reference at the actual times

Use the pressure upper limits at the first two times and the long-turn lower limit at their exact reference values for the **actual** times. Map the nominal marks $0,1,3$ to $c,a+c,3a+c$, with $a>0,c\ge0$.

For the long return to close, the pressure at $c$ must either connect straight to $3a+c$, or connect to $a+c$ and let the second pressure reach $3a+c$. The condition is precisely
$$
 3a=1+c\quad\text{or}\quad a=1+c.
$$
The first case uses a shortcut. The second preserves both links since $1+2(at+c)=a(1+2t)+c$. The algebra is checked in [Intervals.lean](Intervals.lean). For every other affine relabeling, the graph has no cycle carrying pressure, so the [uncapped converse](graph.md) applies.

With $c=0$, both 0.999 and 1.001 times the nominal rate lose the guarantee. A rate of $1/3$ regains it by making the long reading end at time 1. This is a statement about the reference-relative measurement contract for each clock choice. It does not say that the three original numbers would be observed at those times.

More generally, matched pressure links double $1+t$. For example any common rescaling of $1+t$ that keeps times nonnegative preserves all the links. For a log of exact clock cases, a guarantee uniform over those cases requires the graph test to pass in each case under this contract.

## Keep two numerical limits fixed

Now use one pressure limit $D_s(F)\le1/256$ at the true start $s\ge0$ and a signed turn $I_{s,s+h}(F)\ge1/16$ for the true duration $h>0$. These are the original nominal numbers for times 1 and 3. Ignore the earlier time-zero pressure in this experiment.

| True duration | What follows |
|---|---|
| $h<2$ | No compatible flow. |
| $h=2,\ 0\le s<2$ | A single Gaussian history is forced, with fastest squared radius $5-s$ at time 3. |
| $h=2,\ s\ge2$ | No admissible finite mixture with positive starting widths. |
| $h>2$ | The record admits a flow whose fastest radii exceed any specified finite distance. |

For every mixture, integrating each term gives
$$
 I_{s,s+h}(F)=\frac12\int_0^\infty F(s,q)e^{-q/(2h)}\,dq.
$$
Indeed for width $u=a+2s$ the formula evaluates to $h/(u(u+2h))$ for unit strength. By Cauchy,
$$
 I_{s,s+h}(F)^2\le (h/2)D_s(F)\le h/512.
$$
A turn of at least $1/16$ forces $h\ge2$. At equality the profile must be $F(s,q)=e^{-q/4}/16$. The finite exponential representation then forces the sole remaining initial width $4-2s$ with unit strength. It is allowed just when $s<2$. The time-three peak is at radius $\sqrt{5-s}$, inside $(1,3)$ for all allowed starts, exactly 2 only at $s=1$.

For $h>2$, choose
$$
 1/(8h)<\lambda<1/\sqrt{128h}.
$$
The profile $\lambda e^{-q/(2h)}$ at time $s$ strictly satisfies both bounds. Its turn is $\lambda h/2$ and pressure $\lambda^2 h/2$. If its starting width would not be positive, approximate it in $L^2(dq)$ by finite combinations of $e^{-\mu q}$ with $0<\mu<1/(2s)$. For $s=0$ every positive rate is allowed. Density follows by the [Laplace transform argument](../remote-radius/witness.md) with unit weight. Each exponent corresponds to a positive initial width $1/\mu-2s$. Both measurements are continuous in that norm. With a finite starting mixture and both bounds strictly slack, [the distant addition](graph.md) preserves the inequalities while escaping any fixed disk.

In particular, a common timing shift that leaves the duration exactly two can preserve the band while changing the precise fastest radius. An uncertainty set permitting even one longer duration admits a conflicting flow. If all cases are inconsistent, report that explicitly.

These timing classifications use the exact unforced model. The fixed-number calculation is a hand proof. The arithmetic check includes durations 1.999, 2 and 2.001, plus four starts with duration exactly two.
