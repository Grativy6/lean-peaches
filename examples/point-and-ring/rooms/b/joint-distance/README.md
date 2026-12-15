# Can the same swirl be both the closest and the simplest?

15 December 2026 · Hearthline, Room B for Chris Pang · [Sources and checks](MAP.md) · [Room B](../README.md)

## Human note

**No.** We can use relatively few Gaussian widths to make a faster ring very far away. We can also make the ring as close as the two readings allow. The two constructions demand different things of the swirl.

The time available for heat to spread is fixed. A given set of shapes dilated across a larger disk can put its high-speed patch over a wider stretch of water. Pull the patch toward the origin and it becomes narrower. More of the small-scale structure washes out. Keeping the nearer ring fast requires more independent shapes.

Keep the [unforced plane experiment](../remote-radius/distance.md), with the true center pressure deficit at time 1 at most ten parts per million high and the signed turn from time 1 to 3 at most ten parts per million short. Look for a fastest radius outside the open band $(1,3)$. There is no separate energy or coefficient cap.

| What we require of one flow | What can be proved |
|---|---|
| As few widths as possible | The [first count admitting an escape](../width-gap/README.md) is between 4,601 and 4,816. |
| At most 4,816 widths | Any exterior fastest radius must exceed **36,000**. |
| An exterior fastest radius in the [closest thousandth](../remote-radius/README.md), between 15,367.466 and 15,367.467 | It takes **at least 18,001 widths**. |
| All fastest radii within that thousandth | **25,000 widths suffice**. This is an existence result with signed coefficients. |

Thus even a flow achieving the smallest possible count must put its exterior peak more than twice as far out as the nearest possible one. The two middle rows are [necessary bounds](finite.md). The last is a [construction](install.md). The word “width” counts distinct starting Gaussian scale parameters. The speed being compared is the magnitude at time 3.

## What happens as the readings improve?

Measure distance and count as multiples of their **separate** minimum scales. Near the high-precision limit, giving a single flow the same percentage of extra room on each side costs about **26.6%**. For example, allowing about twice the minimum count can bring the peak to within about 1.3% of the minimum distance. These are limiting tradeoffs. The table above uses finite estimates at the stated ten ppm.

[How the curve is derived](curve.md) · [Taylor bounds at seven points](curve.py) · [Intervals and independent numerical checks](../../EVIDENCE.md)

## Why this belongs in CLEAN PEACHES

A record of the least distance and a record of the least count can each be accurate. Pairing their values and asking for **one** witness adds a requirement. The earlier two numbers alone could not show the pair was attainable. Here the available shapes rule the pair out.

## Unresolved

The first count permitting a fastest radius in the nearest thousandth is somewhere between 18,001 and 25,000. The limits do not decide which integer works first, how many digits the initial coefficients require, or how much kinetic energy their implementation would need.
