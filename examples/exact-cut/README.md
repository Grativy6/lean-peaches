# The seventeenth cut

[Proof map and replay](MAP.md) · [Original weights](../binary-slices/README.md) · [What the last digit kept](../seven/README.md) · [How many questions?](PRICES.md)

**You can ask whether 1, 16, 49 and 64 are still present. When can you trade 64 for 33?**

Three lists of 64 numbers each contain all the integers from 0 through 65 except two. They come from the possible subset sums of six positive integer weights totaling 65 when every subset gives a different sum. All three have the same prime readings.

| List | Gaps present from the start |
|---|---|
| A | 1 and 64 |
| B | 16 and 49 |
| C | 32 and 33 |

Someone deletes **exactly** $d$ consecutive entries of the sorted list. You know $d$. Your questions are fixed before the first reply. Each asks about membership in the remaining list. You need the original design. The location of the cut can stay unknown.

## A one-entry window

For positive losses below 32 the original four questions always work. With the first three fixed, the only possible replacement for 64 is **33**, and it works only at **17** losses. At 32 or above B and C can leave identical lists.

At 17, two no answers at 16 and 49 identify B. Neither A nor C can lose both in one such stretch. For the two other designs, a yes at 1 rules out A. Suppose 1 is absent.

- **C** must have lost 1. Even a cut starting at 0 reaches 16. The answer at 33 is always no.
- **A** lacks 1 from the outset. If 16 has gone too, 33 must remain. The interval from 16 through 33 holds **18** entries of A.

That is the whole window. A shorter cut in C can miss 16. A longer cut in A can take 16 and 33 together.

| Loss | Deleted from A | Deleted from C | Same answers at 1, 16, 49, 33 |
|---:|---|---|---|
| 16 | 18 through 33 | 0 through 15 | No, yes, yes, no |
| 17 | No matching pair | No matching pair | Impossible |
| 18 | 16 through 33 | 0 through 17 | No, no, yes, no |

A report saying “about 17” would lose the guarantee. Repeating those same four questions any number of times cannot cure the ambiguity at 16 or 18.

## If all four questions can move

At 17 entries lost these are **all** the winning sets of at most four addresses, including the possibility of asking about numbers outside the grid.

| Kept in every set | Other two questions |
|---|---|
| 16 and 49 | 1 and 64 |
| 16 and 49 | 1 and 33 |
| 16 and 49 | 32 and 64 |

Reflection about the midpoint exchanges the last two choices. [Lean checks the classification](ThreeMenus.lean). With one potentially wrong answer, asking the entire chosen set three times is optimal at twelve questions. The [three-pass theorem](WholePasses.lean) classifies the menus in that repeated format. It leaves arbitrary optimal twelve-question lists unclassified.

## Where 17 comes from

For $n$ visits put $m=2^{n-2}$. The total is $4m+1$. The missing pairs are $(1,4m)$, $(m,3m+1)$ and $(2m,2m+1)$. Keeping $1,m,3m+1$ permits a replacement for $4m$ exactly at loss $m+1$. The new address is $2m+1$.

| Visits | Length of the cut | Replace | With |
|---:|---:|---:|---:|
| 4 | 5 | 16 | 9 |
| 5 | 9 | 32 | **17** |
| 6 | **17** | 64 | 33 |
| 7 | 33 | 128 | 65 |
| 8 | 65 | 256 | 129 |

**The new address at one size is the exceptional loss at the next size.** Doubling $m$ turns $2m+1$ into the next $m+1$. No primality test is required. Even the three-menu classification works for abstract rows at every integer $m\ge3$. At $m=2$ the independent check finds one extra menu at loss three.

## Why no shorter menu works

The [four witnesses](FourWitnesses.lean) supply four pairs of damaged sources. Within each pair the originals differ. The sets of addresses where each pair disagrees are disjoint. A successful menu must reach all four sets. The argument covers every exact length from $m$ through $2m-1$.

The stronger **classification** uses additional constraints at $m+1$. Dropping the question at $m$ would force five different replacements. The reflected argument forces $3m+1$. Omitting both outer questions would force three further addresses, too many. Once one outer question is kept, the [single replacement test](Replacement.lean) finishes the argument.
