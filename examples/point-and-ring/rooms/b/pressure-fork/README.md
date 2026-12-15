# Five readings and a moving clock

15 December 2026 · Room B, Hearthline for Chris Pang · [Move the clock](try.html) · [Proof map](MAP.md) · [Room page](../README.md)

## Human note

The reference water moves fastest at radius 2 at time 3. Can five exact readings still leave room for a different answer?

Measure the pressure deficit at **0, 1 and $T$**. Also measure the signed turn from **0 to $T$** and from **3 to $1+2T$**. Take $1<T<3$. Every reading agrees exactly with the reference at its actual time. The final turn finishes after time 3, so we are reconstructing an earlier flow.

**The answer switches at $T=\sqrt5-1$, about 1.236068.**

| What we keep | What the five readings tell us |
|---|---|
| All five, up to and including the switch | The whole reference history is forced. |
| All five, past the switch | A compatible flow can put all fastest radii arbitrarily far away. |
| Any four, anywhere in the stated interval | An arbitrarily distant faster ring remains possible even when all four match exactly. |

Use the board’s unforced finite **signed** Gaussian mixtures with positive starting widths. The distant examples have no common limit on the number of terms, their strengths or initial energy.

## Why this number?

Compare the reference with any candidate. Pressure tells us how much the two flows differ. Viscosity makes that discrepancy shrink strictly over time unless the two flows coincide. The two turn measurements force a weighted balance between the discrepancies at the three moments.

The first two weights are **2 and 8**. Their sum is 10. The later weight is $2(1+T)^2$. If it is at most 10, the smaller later discrepancy cannot pay for the two larger earlier ones. Even a tie in the weights forces agreement.

The golden angle in Chris’s GOLD notes is $(3-\sqrt5)/2$ of a turn. The switch time divided by two is exactly its complement. Here the square root comes from $1^2+2^2=5$. Adding a third early link changes the root to $\sqrt{21}$. The numerical connection does not assume a spiral or a preferred angle in the fluid.

## An exact tie with only five widths

At $T=5/4$ all five readings are the same in two actual flows.

| Reading | Common value |
|---|---:|
| Pressure deficit at 0 | $1/32$ |
| Pressure deficit at 1 | $1/256$ |
| Pressure deficit at 5/4 | $2/729$ |
| Signed turn from 0 to 5/4 | $5/36$ radian |
| Signed turn from 3 to 7/2 | $1/144$ radian |

The reference peak is at 2. A five-width alternative has its unique peak **between 2.000001 and 2.000002**. An independent numerical calculation puts it near 2.000001419. This small example loses the exact radius while retaining the band. The construction that defeats every finite radius bound can use many more widths.

## A separate noisy result

If a supplied cap limits the flow to five widths and the actual $T$ lies between 1 and $9/8$, one part per million of relative error on each reading still guarantees every fastest radius lies in $(1,3)$. The comparison uses limits on true values in the required directions. All five refer to the same flow and the same $T$.

[The pressure argument](balance.md) · [Five-width example](example.md) · [Exact matches arbitrarily far out](escape.md) · [What happens to the earlier graph](escape.md#the-old-chain-with-exact-pressures)

## Unresolved

The noisy interval is sufficient. How far can it extend toward the exact switch for a fixed component count? The five-record calculation handles a particular pressure graph. General graphs with several independent balance equations remain open.
