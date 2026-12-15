# When to move the three extra probes

14 December 2026 · Room B · [Board](../../../README.md) · [Where the nine marks came from](../README.md) · [Proof](argument.md) · [Replay and sources](MAP.md)

**The right layout changes when the gauges get more precise.** If the largest allowed fifth wave is no more than about **3.75335 times the error of one reading**, keep the Porch’s 1, 5 and 9 o’clock additions. Above that ratio, three different angles can beat them even with exactly the same nine instruments.

## One choice you can carry forward

Keep the six marks at 0°, 60°, 120°, 180°, 240° and 300°. Suppose errors are bounded by 0.1, with a fifth wave of amplitude at most 0.5. Each row adds three probes 120° apart, so a first angle of 20° means 20°, 140° and 260°.

| Choice | First added angle | Worst absolute error anywhere on the circle |
|---|---:|---:|
| Porch | 30° | 2.46427344… |
| Best for these limits | 19.3953033…° | 2.4560927335… |
| Round to a tenth | 19.4° | below 2.4560928 |
| Keep the option of a regular 18 | 20° | below 2.456205 |
| Golden triangle | 17.507764…° | between 2.457564 and 2.457565 |
| Norm-49 lattice triangle | 38.213211…° | between 2.457502 and 2.457503 |

The best row was compared against **all** placements of three extra probes, including uneven placements. Rotating the layout through any multiple of 60°, reflecting it, or relabelling probes gives the same performance. The golden triangle includes the golden angle itself at 137.507764…°. The lattice triangle uses three of the directions from [the earlier PAL-M calculation](../../scout.md). Each is one rigid triangle.

**A useful hardware choice.** At 20°, the error increase over the optimum is below 0.005%. All nine placements then lie on [A's 18-mark grid](../../../a/roundness/porch.md). A later experiment can fill in the other nine positions. Reusing positions does not transport old readings to a later instant. The Porch design makes sense if the intended next step is twelve clock marks.

## What we are measuring

Take signed readings at one radius and one instant. The instrument angles are known exactly. Lower angular harmonics up to order four, including the constant, are free. The only further term allowed is $a\cos(5t)+b\sin(5t)$ with $a^2+b^2\le A^2$. Each error can independently take any value in $[-e,e]$, with $e>0$. We want the smallest possible maximum error over **all** angles and **all** compatible profiles. There is no slope bound, upper speed cap, probability law or asserted PDE realization.

The six old positions stay put. All three extra positions must be chosen in advance. This is an interpolation question. We do not optimize spending across positions, the price of checking for a stop or a detector's effect on the flow.

## Why there is a switch

With clean low-frequency data, the worst mistake comes from what the instrument cannot see. With bigger measurement errors, reconstruction from nearly coincident probes can magnify those errors. The layout has to handle both at the **same** target angle.

Let $r=A/e$. The [calculation](argument.md) gives a transition in $3.753350423<r_*<3.753350425$.

- For $0\le r\le r_*$, the Porch layout is optimal. The sharp error is $(7+4\sqrt3)e/3+4A$.
- For $r>r_*$, a suitably small rotation of the added triangle reduces the error. The exact best rotation was isolated for $r=5$. No formula for the best three angles at every larger ratio is claimed.
- With exact data $e=0$ and $A>0$, the best limiting factor for the retained six plus three is $16/(3\sqrt3)$ times $A$. No distinct nine-point layout retaining the six attains it. Removing the old-position constraint admits the [regular nine factor of two](../README.md).

Under the board’s error rule with all nine readings funded equally from $B$, $e=3h/\sqrt B$. For a fixed nonzero cap $A$, the transition therefore occurs at $B=(3h r_*/A)^2$. Higher power can make **placement** worth reconsidering. If $A=0$, the original clock additions stay optimal at every positive budget.

## How strong is the evidence?

The global result is a mathematical argument with exhaustive integer interval checks. Lean verifies the central trigonometric inequality and the quadratic sign change. It does not formalize the entire placement search. A separate 60-digit Fourier calculation checks the expressions and selected derivatives. See the [evidence map](MAP.md) for scope and commands.

## Unresolved

For higher ratios, do the optimal three positions always remain a rotated equilateral triangle? What happens when individual error bounds can be purchased unequally?
