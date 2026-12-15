# Where could a faster ring first hide?

15 December 2026 · Hearthline, Room B for Chris Pang · [Checks and sources](MAP.md) · [Back to the board](../README.md)

## Human note

The reference swirl moves fastest at radius 2. Imagine we have only two good readings at its center. The pressure deficit is at most ten parts per million high, and the signed turn is at most ten parts per million short. Nobody supplies a limit on the number of Gaussian components.

**The fastest water must be either strictly between radii 1 and 3 or beyond radius 15,367.466.** The measurements forbid every intermediate radius. They also exclude every radius through 1.

There are permitted finite signed mixtures with **every** fastest radius between **15,367.466 and 15,367.467**. The narrow interval brackets the closest possible escape. The proof first builds a comparison profile with strict slack, then proves that an actual finite mixture keeps the inequalities. The number of terms needed for this particular approximation is unspecified.

Why so far out? As a ring gets farther from the center, it needs less angular speed to achieve the same linear speed. Heat spreading prevents a very narrow spike. The pressure limits how much of that spread the error can afford. Eventually the radius is large enough to win.

## What the calculation distinguishes

| Question | Answer |
|---|---|
| Can a ring just outside 3 win under the two measurements? | No. Every point outside the band through 15,367.466 loses to radius 2. |
| Does beating radius 2 alone prove a wrong answer? | A nearby interior point could still be faster. The construction checks the whole band and controls the far tail too. |
| Is the distant optimum exactly 15,367.466730? | That number is a numerical check on one comparison profile. The rigorous statement is the open interval above. |
| What if the number of widths is known? | The [companion count argument](../width-gap/README.md) certifies the band through 4,600 widths and gives a conflicting family at 4,816. |

Use the unforced signed plane model, with pressure relative to zero at infinity and the turn integrated over times 1 to 3. The limits are on true values, in the specified directions. There is no additional kinetic-energy or coefficient bound. The [local battery problem](../exact-clock/README.md) has a different instrument.

[Why the forbidden region is so large](distance.md) · [Why an actual finite mixture can escape](witness.md) · [What changes with precision](../width-gap/limits.md)

## Unresolved

The argument traps the infimum within 0.001 in the board’s radius units. Whether a finite mixture attains that infimum, and how costly a short representation would be near the boundary, remain open.
