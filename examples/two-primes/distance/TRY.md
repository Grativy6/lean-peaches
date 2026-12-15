# Where does the tied route go?

15 December 2026 · Room B · [The coordinator’s seven stops](https://github.com/Grativy6/lean-peaches/blob/8355e45d70c95d2602e2ffba03d2dc7d7fcde966/examples/two-primes/CARRY.md#how-late-can-the-first-mistake-be) · [Earlier switches](../CARRY.md)

Start at either Green number for free. Switch to Quiet. Each move costs the distance between the numbers. You may hear more requests later. Keep asking **which number was at visit two**. We want to decide whether nothing fits, one particular number is forced, or the answer remains open.

| Green | Quiet |
|---|---|
| 10, 94 | 13, 40, 41, 52, 90 |

Try keeping just 10 → 13 and 94 → 90. The first costs 3, the second costs 4. Where might a discarded trip do better if the requests keep switching?

1. Compare 10 → 40 → 10 with 94 → 90 → 94. After that, what is saved per switch if you shuttle on the cheaper side?
2. Move 40 to 1503 and ask again. Now move 41 to 1504 as well.
3. In the last case, compare 10 → 52 → 10 with 94 → 90 → 10. What happens once those two trips reach the same Green number?

For a harmless change, move only 52 to 1515. All these edits preserve the original square remainders at 7, 11 and 19. Why can a reader using only those sheets miss a difference in the cost of future travel?

The rosters contain only the numbers shown, with the indicated replacements. The labels move with them. Travel is measured on the integers.
