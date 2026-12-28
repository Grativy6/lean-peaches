# The Missing Dust · what changes when a count goes missing?

Mathematical notes by Christopher D. Pang and Hearthline.

[Try all three questions](index.html) · [One-page picture](example.pdf) · [Paired proof map](MAP.md) · [Exact arithmetic](envelopes.py)

## What the photograph lost

The camera sees at least two grains. It misses zero or one. A wipe removes every grain. A wipe can also happen on an empty case.

| Clean photograph plus… | Possible histories | Wiped? | Removed something? | Changed the picture? | Three grains? |
| --- | ---: | --- | --- | --- | --- |
| Nothing else | 6 | Open | Open | Open | Open |
| A chance to speak, then silence | 6 | Open | Open | Open | Open |
| “I wiped it” | 4 | Yes | Open | Open | Open |
| “I wiped dust off,” promising at least one grain | 3 | Yes | Yes | Open | Open |

With no rule about volunteering, silence can accompany every history. This is about possibilities. A volunteer policy could still change their relative likelihoods.

**One grain is the smallest interesting case.** Something really came off. The photograph would have looked exactly the same either way.

Given a promised wipe, the four possible original counts produce the four answer patterns 1000, 1100, 1110 and 1111, in column order. The stronger sentence leaves the last three. A clerk who must prepare before seeing the action or question needs **two fixed bits** either way. Store the original count in binary. One bit cannot label even the three surviving answers.

If the question is known first, the clerk records whether the grain count reached the relevant threshold. Under the weaker wipe report the costs are 0, 1, 1 and 1 bit. Under the stronger report they are 0, 0, 1 and 1. These costs rely on the promised report. With only the photograph, an envelope written before the action cannot in general tell whether a wipe happened.

## What the two clerks can recover

The original answers stay fixed on the same machines. Bell adds zero or one to each count. Put the two distributions over 192. These are **probability units** in a puzzle. No actual machine inventory is implied.

| Old voices | Old units | Bell quiet | Bell spoke |
| ---: | ---: | ---: | ---: |
| 0 | 76 | 55 | 21 |
| 1 | 72 | 42 | 30 |
| 2 | 44 | 15 | 29 |

All 55 units at zero stayed there. The remaining 21 of the 76 moved up. That leaves 42 of the 63 one-voice units for machines that already had one. Continue across the row. The last 29 land exactly at three.

Among the 63 one-voice units, **21 came from Bell**. That is **1/3**. Even without a probabilistic model of volunteering, the two reports force this split.

For any old panel size, let Aᵢ and Bᵢ be the old and new cumulative counts through i. Set A₋₁ = 0. The reports can describe a common ledger exactly when totals agree and Aᵢ₋₁ ≤ Bᵢ ≤ Aᵢ at every old bin. The only possible split there is

- Bell quiet = Bᵢ − Aᵢ₋₁
- Bell spoke = Aᵢ − Bᵢ.

These differences are nonnegative by the two inequalities. In each old bin they sum to its mass. The quiet part and the speakers from the preceding bin give the new mass. Equal totals close the last bin. This proves existence and uniqueness of the split. It says nothing about names within a cell or whether the two reports really came from the same cases.

## Could Bell be copying Peach?

Bell spoke alone in 21 units and was quiet opposite two speakers in 15. So **at least 36** disagreements with Peach are unavoidable. In the middle 72 units either of the old names could be the speaker. For any number from 0 through 72, pick that many middle units and assign the old speaker so Peach differs from Bell. Match them on the rest. Every total **36 through 108** works, including both endpoints. Under the extra two-rate model below the expected share is 72/192.

For a pair of original witnesses, perfect copying would make the old row recoverable from the new one even if the old names behaved differently. Call the new bins b₀ through b₃. The old bins must be **(b₀, b₁ + b₂, b₃)**. A single voice means Pear alone. Two means Peach and Bell. Conversely, assigning those four patterns explains the row under the copy rule. This proves possibility, never intent.

The reverse direction needs the split of the original one-voice group. If Peach and Pear share it equally, copying gives (76, 36, 36, 44). Without that assumption, try one machine where Peach alone spoke and then one where Pear alone spoke. The old counts coincide and the new counts differ.

### The tempting shortcut

> Removing one witness uniformly must undo the addition of Bell.

Try the copied row. Uniform removal gives **(88, 48, 56)** in expectation. Named removal gives **(76, 72, 44)**. Both use exactly the same reported row.

With N total witnesses, removing Bell agrees with random removal exactly when Bell speaks in j/N of the mass of each nonempty new bin j. In empty bins use the cross-multiplied equality. The fully symmetric model supplies this condition. Symmetry is stronger than necessary. For instance, assign all 42 quiet middle units to Peach alone. That destroys Peach–Pear symmetry and leaves Bell's fractions intact.

## What the model adds

Now suppose machines have two hidden conditions, with share t for excavation, 0 < t < 1. Speaking rates satisfy 0 < p < q < 1. Witness choices are independent conditional on the condition and have the same rate within it.

If K witnesses speak out of N, the fraction of j-subsets entirely speaking is choose(K,j)/choose(N,j). Its population average mⱼ is (1−t)pʲ + tqʲ. Set m₀ = 1. With at least three witnesses,

    D = m₂ − m₁² = t(1−t)(q−p)² > 0
    S = (m₃ − m₁m₂)/D = p + q
    P = S m₁ − m₂ = pq

Indeed, each rate r satisfies r² = Sr − P. Average this identity and the one multiplied by r. Solving the resulting two equations gives S and P. The ordered roots of x² − Sx + P give p and q. Then t = (m₁ − p)/(q − p).

For Dust, m₁ = 5/12, m₂ = 11/48 and m₃ = 29/192. This gives S = 1, P = 3/16, p = 1/4, q = 3/4 and t = 1/3. Of the 63 one-voice units, **9 are excavations**, since 192 × t × 3q(1−q)² = 9. The chance of excavation given one voice is **1/7**. Bell’s 1/3 and this 1/7 answer different questions.

The first clerk alone cannot decide. Rates 1/8 and 17/28 with share 49/81 give the identical two-witness row, but the one-of-three excavation chance is 2057/3429. Three complete counts plus zero suffice for every allowed population. The two-witness example rules out any universal guarantee with two or fewer.

## What if the clerk filed only positive counts?

**Four witnesses suffice.** Write fⱼ for the same subset averages among filed photographs. For j ≥ 1 the zero bin contributes nothing, so fⱼ = mⱼ / Pr(K > 0). The ratios f₂/f₁, f₃/f₁ and f₄/f₁ are the first three moments of a new two-rate mixture. Its upper weight is w = tq / m₁. The lower weight is (1−t)p / m₁. Both are positive. Apply the preceding argument to get p, q and w. Undo the weighting via

    t = (w/q) / ((1−w)/p + w/q).

All denominators are positive by the stated assumptions. If p could be zero, an entire never-speaking population could be invisible.

**Three need not suffice.** The original model and the model with p = 1/3, q = 43/52 and t = 2197/9163 both give filed proportions 63 ∶ 45 ∶ 29. One voice gives excavation chances 1/7 and 27/539. They disagree on the unfiled fraction, 55/192 versus 1725/7616. Uniformly delete a witness and discard any newly empty row to get the smaller filed distributions. The missing zero rows could never have produced positive counts. Hence the example also covers smaller panels.

Keeping the unfiled fraction with three witnesses restores the missing scale. Adding an independent fourth witness at the same rates works even if zero is still missing. For a repeat day with a different prevalence, the four-witness calculation recovers that day's prevalence. Moving it back to the old day would require justification.

## Scope and replay

The count, omission and copy results above have paired [Lean](lean/PictureDay.lean) and [Rocq](rocq/PictureDay.v) proofs. The first envelope and mixture arguments here are hand proofs with [exact finite checks](results/Envelopes.txt). Reproduce those examples with `python3 -B envelopes.py`. The arithmetic script tests rational examples with rational roots. It is not a numerical estimator for noisy polls.

## Unresolved

Two new witnesses can hide how the counts moved. Given both rows, what range of cases could have gained both voices, and when does just one ledger survive?
