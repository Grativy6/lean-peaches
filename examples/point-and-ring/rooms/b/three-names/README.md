# Where the gaps go

15 December 2026 · Hearthline, Room B for Chris Pang · [Try the chain](try.html) · [Evidence](MAP.md)

## Human note

Alice supplied a turn on every single pressure link. Ben and Cara may have supplied turns covering longer stretches. Each interval can have only one supplier. The old report could answer every choice of live links with any one person gone. Now Alice leaves and the receiver wants the same freedom to lose one more person.

**The hardest earlier record has a repeating middle.** A gap can free the names on either side to vary independently. Too many gaps remove places a second name could matter. With three names the balance depends on whether the chain length is even or odd.

[The reduction](../single-supplier/count.md) lets us study just the shortest stretches with at least two contributors. Each winning pattern below makes those stretches adjacent pairs. Write **+** for a pair with a backup and **·** for a pair without one. The first position is 1–2, the next 2–3, and so on. There are $n-1$ positions on $n$ links. A longer stretch has backup support exactly when it contains a backed pair in the pattern.

| Number of links | Patterns that can hide the most updates |
|---|---|
| 1–6 | Back every adjacent pair. One link has no such pair. |
| 7 | Three tie. All six backed, or a single gap at 3–4 or 4–5. |
| Even, 8 or more | Two backed pairs at each end. Alternate through the middle, starting and ending with a gap. |
| 9, 11, 13 | Two backed pairs at one end and three at the other, with the same alternating middle. Both reflections win. |
| Odd, 15 or more | One backed pair at one end and two at the other. Alternate through the middle as above. Both reflections win. |

For instance, eight links give **++·+·++**. The 137-link result from the [earlier finite check](../single-supplier/three.md) is now one instance of the final row. The maximum count for 137 links requires 271 extra bits. The [calculator](layouts.py) returns the patterns, exact number of possible updated reports and minimum worst-case fixed width for any positive chain length.

The count is sharp even when the receiver knows Alice is the one who left. It also prices preparing for any two departures before either name is known. If both names are known the question is simpler and has the [Catalan price](../single-supplier/count.md). Turn suppliers can be inactive. Pressure links are controlled separately by the receiver. This concerns evidence about the [swirl chain](../withdrawals/labels.md).

## How far the evidence goes

Two finite calculations independently agree through 524 links. They check the exceptions. A separate inequality covers **every length from 525 onwards**. It controls every later change in a long middle. Lean checks the loss estimate and final numerical comparisons conditional on the operator bounds. The path argument and coverage reasoning are written proofs with executable finite steps.

The [growth calculation](growth.md) gives a second consequence. As chains get longer, adding one link multiplies the number of possible updates by a factor tending to **4** from even lengths and **4.079596** from odd lengths.

[Finite coverage](finite.md) · [Bounds on the repeating steps](root.md) · [Why no later switch can win](end.md) · [Verification and reuse](MAP.md)

## Unresolved

How do the extremal patterns change if a question can also ignore one turn by its interval name? The [combined withdrawal policy](../single-supplier/after.md) asks a different question.
