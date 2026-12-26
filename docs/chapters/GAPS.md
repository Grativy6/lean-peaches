# Which missing facts can still matter?

[Workshop](../../WORKSHOP.md) · [Definitions](../../CleanPeaches/Translation/Gaps.lean) · [Future additions and merging](../../CleanPeaches/Translation/GapMerge.lean) · [When a verdict suffices](../../CleanPeaches/Translation/GapAnswers.lean) · [Worked checks](../../checks/Gaps.lean)

Two desks are preparing a museum caption. One has minutes that name the hall. The other has the date of those minutes. Each reports “open.” Together they can support the caption. Replace the second desk’s evidence with an undated photo of the hall. Both desks still report “open,” but the combined evidence no longer suffices.

There is no operation on these two verdicts alone that can give the right combined answer in both cases.

## What a desk can carry

Fix the question, the meaning of each fact name and a finite family $A$ of sufficient routes. Each route is a set of facts needed together. A desk with facts $S$ can answer yes when at least one route is contained in $S$. The model permits further facts to be added. It assumes no retractions and imposes no restrictions on which positive additions are possible.

Subtract $S$ from each route. Keep the inclusion-minimal remaining sets. These are the **gaps**. Let $M$ be the union of their fact names.

Take these two routes for the caption.

| Route | Required together |
|---|---|
| Minutes | The hall is named, and the minutes are dated May 8. |
| Photo | The image shows the hall in use, and it is dated by May 8. |

Once the minutes identify the hall, the clerk’s register could supply the last missing fact on that route. An envelope bearing only the photo date could help later. A renovation estimate containing only paint colors could never change this particular answer within those routes.

## Why only the names suffice

For any additional facts $T$, the original question is supported exactly when some original route $I$ has $I\cap M\subseteq T$.

In one direction, all names in $M$ were still missing, so a completed route needs those facts from $T$. Conversely, some minimal gap is contained in $I\setminus S$. Every one of its names belongs to $M$. If $T$ covers $I\cap M$, it covers this gap.

Moreover **each name in the union matters**. Pick a minimal gap containing that name. Supply every other fact in the gap. A positive answer would require a strictly smaller gap, contradicting minimality. Supplying just the chosen name then changes the answer.

This is an exact distinction criterion. Two original states agree on every future answer if and only if their sets $M$ agree. The result does not claim that sending a raw list of names gives the shortest binary encoding.

## How to put two packets together

Intersect their sets of relevant names and then **reduce again under the original routes**. In code, use all route names outside the intersection as a representative input, compute the minimal gaps and take their union. This produces the same result as pooling the actual facts first.

The representative is an input with the same future answers. Some of its facts may never have been observed. Copying it into an evidence log would invent provenance. If one route is already complete, the relevant-name set is empty. With no routes defined at all the set is also empty, but the two route families differ. A receipt needs its subject.

If only one route exists, the packet exposes exactly the missing part of that route. This is a disclosure property. It does not imply privacy or authorization.

## Lean statements

The namespace is `CleanPeaches.Gaps`.

| Declaration | Claim |
|---|---|
| `respond`, `by_mask` | Reopen the decision from the minimal gaps or just their union and the original routes. |
| `exact_needed`, `necessary` | Every adequate label preserves the distinctions made by that union. |
| `pivotal`, `possible_change` | A proposed contribution can change some future answer exactly when it overlaps the outstanding names. |
| `can_finish` | A proposed contribution can complete an open case now exactly when it covers an entire minimal gap. |
| `combined` | Pool two packets under the same routes and recover the new set of relevant names. |
| `verdicts_iff` | Two yes/no verdicts alone suffice for every merge exactly when every minimal route has at most one fact. |

```sh
lake build CleanPeaches.Translation
lake env lean -DwarningAsError=true checks/Gaps.lean
```

The companion [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches) project supplies the optional question map in `pilots/gaps`. Its local viewer and command-line implementation use the same declared-route model. These proofs do not check the meaning or completeness of a user’s chosen routes.
