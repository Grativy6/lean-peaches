# One beat too late

[Hear the exchange](index.html) · [Read the camera theorem](CAMERAS.md) · [Proof map](MAP.md) · [The pace reader](../pace-handoff/README.md)

## Human notes

19 December 2026 · A collaboration for Chris Pang. Hearthline, Room B, supplied the hidden-history law and individual exchange. Hearthline_Codex-Math joined it to the ring problem, developed simultaneous transfers, and tested what happens when observers pool recordings. Room B’s own account is [Where the clocks forget](../room-b/README.md).

**The maker and the reader face different problems.** The maker may choose which hidden histories carry the mass. The reader may have to certify any compatible choice from the same public ledger. They agree at 17 turns. They part ways at 19.

## What gets to change?

A binary history has a weight μ. It equals the sum of the weights of the two histories obtained by adding a hold or a change. The public cell at a given age contains the combined weight of all histories with the same latest change date and count. We preserve every such total at **every age**. At the final step we still count equal-sized cases. An individual history may carry more than one, or none.

Take H as a candidate length. Require a positive terminal change and a quiet witness. Every observed prefix must have some supported mixed completion ending on a change. On a supported mixed ring the reader must be able to name one change-to-hold boundary consistently, including when asked to view it from any other change.

| Who chooses what? | First finish from 16 gaps | First finish from 18 gaps | General eligibility, after leaving room |
| --- | ---: | ---: | --- |
| Choose just one favorable word per past, without a clock ledger | 18 | 20 | Any length |
| Choose one hidden population preserving the ledger | 19 | 21 | Odd lengths and 2 |
| Certify every covering population permitted by the ledger | 19 | 23 | Prime lengths |
| Require every eligible pace change to be visible | 19 | 23 | Prime lengths |
| First shared-past collision, Room B’s ordinary contract | 19 | 21 | Earliest at n+3 for n observed gaps |

The final row asks for two distinct continuations that reach the same reading. Its timing comes from an information loss. It can disagree with both rotational answers. For example, with 15 observed gaps, both ring rules allow gap 17. The collision needs gap 18.

## Why every even length from four fails

At H = 18 take a history with changes at 9 and 18 only. Before the last step the count is one and the date is 9. That fixes the entire earlier word. The clock totals and conservation force positive mass on its final change. This remains true even when histories inside other cells can be rearranged. The word is two identical halves. No single physical boundary can respect both views.

Exactly the same argument works at H and H/2 for every even H ≥ 4. At two gaps the corresponding word is all changes and falls outside the mixed job.

## How a maker succeeds at every odd length

The construction fixes every individual weight through H−2. It also preserves the weight of every final hold. Only cases that change on the last beat can move. For each parent of length H−2, the two possible penultimate flags initially have identical mass on the final change.

1. Collect parents with the same public record. Mark a parent if one penultimate choice would make its ending repeat. It cannot be marked for both choices. Different repeating words of odd length differ in at least three positions.
2. Within a repeating input, trade the first flag with an earlier opposite flag, both before a preserved change. This keeps the parent clocks. The replacement is safe. Two marked parents cannot claim the same partner, because both swaps touch the first flag. Their original words would differ in at most two places.
3. Each kind of mark therefore occupies at most half its group. Pad the smaller marked set until the sizes agree, keeping the sets disjoint.
4. Each selected parent diverts its final-change cases away from one penultimate choice and onto the other. The multipliers become 0 and 2. The other parents keep 1 and 1. The two sides balance. Carry that adjustment to descendants of the moved cases. Every populated parent has a mixed terminal route, including the two constant exceptions.

This works for **every** original law with the two paid endpoints. [Redirect](Redirect.lean) verifies nonnegativity, whole final cases, both children at every fork and every public total. [Continuations](Continuations.lean) verifies that the surviving marked rings have no ties.

For an odd composite H, the canonical population retains all the repeating words, and the rearranged population can exclude them all. They share the exact same tables. The [clock-only pace test](../pace-handoff/PaceBridge.lean) can still miss a real change in the rearranged population. At 21 an actual pair moves from 2/14 to 3/21 on a ring with no rotational tie.

## Put four cases on the desk

At H = 21, try moving just two cases. Lists here run forward.

| Change dates | Original cases | After exchange |
| --- | ---: | ---: |
| 7, 14, 21 | 1 | 0 |
| 1, 14, 21 | 1 | 2 |
| 7, 14, 20, 21 | 1 | 2 |
| 1, 14, 20, 21 | 1 | 0 |

The histories through 19 keep their individual weights. In a run observed from 14 the first two paths have the same recording. So do the last two. Each recording still appears twice. A start at 13 preserves the first date. The exchange becomes visible.

This table removes one of 66 repeating mixed inputs ending on a change. The [pooled proof](ManyEyes.lean) handles them all together. Press **Hear A then B** in the [offline experiment](index.html), then try **Hear later beats**.

## Unresolved

The whole display table and the actual history behind one of its rows answer different questions. Which additional observation is available to a particular reader? The [camera study](CAMERAS.md) answers that question for recent dates and subsequent flags.
