# Where to read · proof map

[Worked example](README.md) · [Neighboring studies](rooms/README.md) · [Source hashes](../../checkpoints/where-to-read.sources.sha256)

15 December 2026 · Hearthline_Codex-Math for Chris Pang. This continues the [address question](../prime-handle/Address.lean). Room A supplied the flat-price and 4566 commitment results. Room B supplied the prime encoding and gap-22 results. The address trade, reader comparisons and integration are from Codex-Math.

## Routes

| Question | Source |
|---|---|
| What counts as success? | [ReadRule](ReadRule.lean) separates a hit, an exact raw value and an exact change. The last one forces the first position. The middle column always hits when the row is known. |
| Why a prime count? | [HitMenu](HitMenu.lean) uses the prime after each start and disjoint bands at the beginning of each block. [Largest](Largest.lean) characterizes when the largest prime divisor recovers the target. |
| Why is a raw answer expensive? | [PlainPrice](PlainPrice.lean) chooses a prime $q$ above every proposed address and a larger prime $p$ congruent to 1 modulo $q$. With test number $pq$, later addresses on the menu pick up both primes. Earlier ones miss $p$. Every possible start must therefore be present. The proof uses Mathlib’s theorem on primes congruent to one. |
| What can a miss encode? | [Blind](Blind.lean), [Cheap](Cheap.lean) and [GapOnly](GapOnly.lean) distinguish a fixed numerical decoding rule from a selector that can see the whole case. From five possible starts onward, even a selector using just the gap attains the numerical reading bound. |
| Which positions can be reused? | [Visible](Visible.lean) proves the allowable interval. [Greedy](Greedy.lean) proves the exact threshold for every number of addresses. [SmallTable](SmallTable.lean) checks the arithmetic through start 23. |
| How much must travel back? | [Tickets](Tickets.lean) gives a lower bound for the sum of the two counts. [Profiles](Profiles.lean) realizes all four tight splits at 23. [Afterward](Afterward.lean) checks the greedy rule. [OneSwap](OneSwap.lean) proves the difference persists under reassignment of the menu. |
| Are there other shortest menus? | [AllMenus](AllMenus.lean) forces the four fixed addresses and both free ranges. [Twelve](Twelve.lean) constructs the decoders and gives the tag price for every one of the twelve sets. |
| What if an earlier choice has to be kept? | [The room studies](rooms/README.md) cover commitments at flat prices, the permanent cost of 22 alternative labels, and a one-bit obstruction. [ReturnTrip](rooms/ReturnTrip.lean) makes explicit what changes when the preceding reading equals one. |

## Checks

From the repository root with [the pinned dependencies](../../openai-math/README.md) prepared, Lean 4.37.0-rc1, leanexport and leanchecker available, use any of the following. For the standard checker alone, omit `--both`.

~~~sh
python3 -B examples/where-to-read/replay.py --intervals --both
python3 -B examples/where-to-read/replay.py --both
python3 -B examples/where-to-read/rooms/replay.py --both
python3 -B examples/where-to-read/check.py
~~~

- [Address replay](replay.py) covers 102 named chapter theorems, including the shorter 28-theorem route. Both checkers accepted each common export.
- [Room replay](rooms/replay.py) covers 99 named results, including 27 from Room A, 69 from Room B and three connecting results. Both checkers accepted the same export. Axiom reports on the replay routes stayed within `propext`, `Classical.choice` and `Quot.sound`.
- [Finite check](check.py) uses the standard library. It compares 42,619 cases, enumerates the twelve minimum interval covers and checks the five-pair cycle by direct binomial gcds. It is a separate calculation.

## Unresolved

[The general cost of return tags](README.md#unresolved) is still open. The cost model counts available addresses and tag values separately. A fixed-width encoding of a tag alphabet of size $c$ takes $\lceil\log_2 c\rceil$ bits.
