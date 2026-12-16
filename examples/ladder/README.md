# One question in 108

[Proof map](MAP.md) · [The test for any budget](CHECKS.md) · [Earlier question](../mixed/README.md) · [The counter gap](rooms/README.md)

**There are 1,949 shortest schedules that can withstand one wrong reply and one blank. At a different budget, asking to save a single end question leaves exactly one schedule.**

## The experiment

At six visits, each original list covers 0 through 65 with two numbers missing. A lacks 1 and 64. B lacks 16 and 49. C lacks 32 and 33. These are the [three possible lists of subset sums](../binary-slices/README.md) for the integer experiment at total 65. They report the same primes.

Delete exactly 17 consecutive stored entries. Fix all your questions in advance. Each asks whether a particular number remains. Repetition is allowed. You want the original design. A reply may be visibly blank or silently wrong.

The number $g=e+2f+1$ measures how far apart truthful transcripts must be when up to $e$ blanks and $f$ wrong answers are possible. [The shortest schedules](../exact-cut/ExactPrice.lean) use $4g$ questions. Count two schedules as the same if only the order differs. Each answer must still accompany its question.

## When a blank and a mistake arrive together

Take $g=4$. Here is the [complete count](CountSixteen.lean) at 16 questions.

| How to assemble the schedule | Count |
|---|---:|
| Four clean quartets, repetitions allowed | 15 |
| One special eight and two clean quartets | 336 |
| Two special eights, possibly the same | 1,596 |
| A sixteen-question piece or its reflection | 2 |
| **Total** | **1,949** |

The [earlier chapter](../mixed/README.md) gives the three quartets and 56 special eights. One of the last two schedules asks these questions.

```text
16 16 16   48   49 49 49 49   1 1   64 64   32 33   31 50
```

To get the other, replace each address $x$ by $65-x$. The two schedules each save one question at the **quarter addresses** 16 and 49 taken together. No combination of earlier pieces can do that.

## When the old pieces run out

Now count questions at **1 and 64** together. They are the two natural gaps of A. Every building block above asks about those ends at least once per unit of distance. Does every shortest schedule have to?

**Through distance 26, yes. At distance 27, no.** This is the first time the reader can save one end question by placing questions elsewhere.

Take 13 possible mistakes and no blanks. Use all 108 positions as follows.

| Address | Copies of each | Total questions |
|---|---:|---:|
| 16 and 49 | 27 | 54 |
| 1 and 64 | 13 | 26 |
| 32 and 33 | 7 | 14 |
| 18, 20, 22, 24, 26, 28, 30 | 1 | 7 |
| 35, 37, 39, 41, 43, 45, 47 | 1 | 7 |

[Lean proves this is the only multiset](UniquePattern.lean) at the minimum length and the minimum end count. The extra requirement on the ends is essential. Repeating the first clean quartet 27 times is also a shortest reliable schedule, with 54 end questions.

Move just the question at 18 to 2. The four large group totals stay the same. The neighboring pair 17 and 18 now gets no question. An A history and a C history can give truthful transcripts differing in only 26 places. Split those differences into two sets of 13 and both histories can send the same slip.

## Which changes still work?

Moving 18 to 64 keeps the 108 questions reliable. It increases the end count to 27. These are two different tests.

| Move one occurrence from | Reliable new destination |
|---|---:|
| 18, 20, 22, 24, 26, 28 or 30 | 64 |
| 35, 37, 39, 41, 43, 45 or 47 | 1 |

These 14 are the only genuine single changes that keep the error guarantee at six visits. The [control](check.py) tests all 20 occupied addresses against all 66 destinations, including each address itself.

Here is how to see it from the [proved criterion](CHECKS.md). A genuine move must increase the end count by uniqueness and the lower bound. The source and destination must lie in the same one of the four count groups. This leaves the fourteen entries above and the two center positions. Removing a center copy would violate its lower bound, which is tight. Moving any listed entry to its indicated end preserves the group totals, relaxes a center bound and supplies the full distance from the two ends alone on every edge.

## Why these addresses alternate

The two rows below form a ladder of possible disagreements.

```text
17 18 19 20 21 22 23 24 25 26 27 28 29 30 31
34 35 36 37 38 39 40 41 42 43 44 45 46 47 48
```

Connect consecutive positions along each row. Also connect each upper position to the next lower position one column to its right. The two ends 1 and 64 together supply 26 of the 27 required differences. Every edge must supply the missing vote. There are seven disjoint horizontal pairs on each row. Fourteen extra questions are available. The quarter counts leave the first upper position and the last lower position empty. The adjacent positions are forced, then the next positions are forced empty, all the way along both rows.

## The general rule

Use the classified rows at known scale $m=2^{n-2}$ for $n\ge4$ visits. All three candidates must be possible at the start. A separate prior might narrow that set at other lengths. Delete exactly $m+1$ stored entries. Put $H=2m-5$.

- Among the shortest schedules the [minimum number of end questions](EndOptimum.lean) is $g-\lfloor g/H\rfloor$.
- Precisely the shortest schedules with at least $g$ end questions [can be assembled](Assembly.lean) from the ordinary quartets, special eights and two reflected sixteen-question pieces.
- At $g=H$ the first exception is forced. At $g=kH$ the [unique schedule attaining the end minimum](UniquePattern.lean) repeats that first pattern $k$ times.
- The [count test](AllDistances.lean) itself works for all integer $m\ge4$, including odd abstract scales. The formula and alternating construction above use even $m$.

| Visits | Entries lost | First distance outside the earlier pieces | Total questions |
|---:|---:|---:|---:|
| 4 | 5 | 3 | 12 |
| 5 | 9 | 11 | 44 |
| 6 | 17 | 27 | 108 |
| 7 | 33 | 59 | 236 |

At four visits the first pattern uses 6 and 11 once each. This explains the [small exception](../mixed/SmallRow.lean) that originally forced a size restriction.
