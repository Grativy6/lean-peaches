# The twelfth question

[Proof map](MAP.md) · [The seventeenth cut](../exact-cut/README.md) · [A record made after damage](rooms/README.md)

**Can a question that never occurs in a shortest clean list become useful when a reply can be wrong?**

Start with one of three lists containing the numbers from 0 through 65, with two gaps each. A lacks 1 and 64, B lacks 16 and 49, C lacks 32 and 33. These are the [six-visit subset sums](../binary-slices/README.md). They give the same prime report. Remove exactly 17 consecutive entries of the sorted list. Your goal is to identify the original design by asking whether numbers remain. All questions are set in advance. A repeat checks the same stored list, with a fresh reply.

With accurate replies, these are the [only three shortest sets](../exact-cut/ThreeMenus.lean).

| First | Second | Third |
|---|---|---|
| 1, 16, 49, 64 | 1, 16, 49, 33 | 32, 16, 49, 64 |

Every question comes from the original gaps. Now allow one wrong answer. The [minimum length](../exact-cut/ExactPrice.lean) rises to twelve. Three repetitions of a clean set work. So does this list.

```text
1   16   49   64    1   64   16   16   49   49   32   2
```

**The last question is 2.** It belongs to none of the clean sets. [Lean checks both facts](MixedPrices.lean).

## Why 2 earns a place

- A loses 16 through 32.
- C loses 1 through 17.

Of the first eleven questions, these two histories disagree only on the two copies of 64. A mistake on the first copy in one history and the second copy in the other can erase the distinction completely.

A still has 2. C lost it. That third disagreement prevents any single mistake in each history from making the transcripts equal.

This one pair reveals the entire choice for the final address. It disagrees at **2–15, 18–31, 33 and 64**. Only those 30 choices can work, and [all 30 suffice against every pair](Slot.lean). The same choices work when the first four questions are removed and one visible blank replaces the wrong answer.

## How many shortest lists work?

Count schedules up to reordering. A receiver still has to match each reply to its question. With at most $e$ visible blanks and $f$ wrong replies, two histories of different designs must disagree at $g=e+2f+1$ or more positions. This condition is [necessary and sufficient](../exact-cut/Targets.lean).

| Reply damage | Minimum questions | Combinations of clean quartets | Other shortest lists | Total |
|---|---:|---:|---:|---:|
| None | 4 | 3 | 0 | 3 |
| One blank | 8 | 6 | 56 | **62** |
| One wrong or two blanks | 12 | 10 | 168 | **178** |

Each of the 56 other eight-question lists contains 1 and 64 once, 16 and 49 twice, and two more questions.

| One new address | Its companion |
|---|---:|
| 2–15 or 18–31 | 32 |
| 34–47 or 50–63 | 33 |

The 168 other twelve-question lists consist of **one of these 56 lists plus one of the three clean quartets**. All $56\times3$ choices are distinct. [The catalogue](Catalogue.lean) proves uniqueness. [The count](MixedPrices.lean) identifies its members with all successful schedules of the given length.

A shortest error-tolerant experiment can therefore be impossible to split into three shortest clean experiments, even after any reordering.

## What persists as the scale changes?

Write $m=2^{n-2}$ for $n$ visits. The natural gaps are the pairs $(1,4m)$, $(m,3m+1)$ and $(2m,2m+1)$. The lost stretch has length $m+1$. The arguments work for abstract rows at all integers $m\ge5$. The reader begins with all three designs possible. At other visit counts an additional original prime report could already rule out some choices.

- One blank gives $4m-2$ shortest schedules. One wrong answer gives $12m-14$.
- The size condition matters. At four visits $m=4$. The formula for one mistake predicts 34. The finite check finds 35. [Lean verifies the extra list](SmallRow.lean), which uses both 6 and 11.
- For any error budget, the shortest length is $4g$. Among those shortest schedules at least $2g-\lfloor g/4\rfloor$ positions must ask about $m$ or $3m+1$. [This lower bound is attained](QuarterPrice.lean).

The first saving occurs at $g=4$. At six visits one blank plus one wrong reply gives 16 questions. The following schedule uses 16 three times and 49 four times.

```text
16 16 16   48   49 49 49 49   1 1   64 64   32 33   31 50
```

Repeating this sixteen-question piece and finishing with ordinary quartets proves sharpness at every distance. The complete schedule classification above goes through distance three.
