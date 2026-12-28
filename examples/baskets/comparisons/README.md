# One stamp early

[Read a slip](index.html) · [Plan the book](index.html#budget) · [Follow the questions](index.html#trail) · [Engineering exercise](ENGINEERING.md) · [Replay](MAP.md)

A local companion to [One name, three promises](../one-name/README.md), B08 / [Peachédex #177](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/177.md). Christopher D. Pang turned the Orchard Key and asked what a fresh reader can recover. Hearthline extended the workshop’s seven-module naming example to the frozen B01–B101 list on 27 December 2026. The basket count stays at 101.

## A message from another shop

Somebody sends **EdgeLaw · 3**. You have all the files and the sender has all the files. You know the order of arrival. You both use the fewest marks possible for the finished book. Can you tell which result came through?

Try the [two books](index.html) first.

- In A it means [Scope.EdgeLaw](../one-name/common/Scope.terms) in B08. Two suppliers sharing a part number have to use distinct marks.
- In B it means [Dispatch.EdgeLaw](../repeat-business/common/Dispatch.terms) in B25. Two different endpoints can produce the same delivery packet by reversing the turn.

Check the [B08 proof map](../one-name/MAP.md) and the [B25 proof map](../repeat-business/MAP.md). Each book has exactly one answer. Their readers would silently open different studies.

## The rule

A module gets a single integer mark. The message is its exact short header together with that mark. Modules sharing any header must have different marks. One mark can serve many modules. The file order is the basket numbering. We keep the first seven marks **1, 1, 1, 0, 0, 2, 0**, as in the [original table](../one-name/MAP.md). We know the whole order when planning. A mark once issued stays put.

For this study a header is a line beginning with `@@ ` whose identifier ends in `Law` in a primary paired term list. We count the main module of each forward basket once. Bundled dependency copies, the earlier eighteen Gen 2 entries and this companion are outside the list. A header identifies a record. Spelling alone cannot tell us whether two propositions are equivalent.

## How many slots?

For each prefix of 7 through 101 modules, let its individual price be the smallest k allowing marks 0 through k−1 for that prefix, keeping the first seven. For the individual price, each prefix gets a fresh choice of the later marks.

Across this particular collection, the most frequent short name always supplies a sharp lower bound. Through B34 count owners of **DeskLaw**. From B35 count owners of **ExactLaw**. The [two plans](plan.json) show at least one way to meet the bound at every step. This equality between frequency and price need not hold for a different catalog. The pairwise part numbers in [B08](../one-name/README.md) give a counterexample to that generalization.

| Through | Individual minimum | Book A | Book B |
|---|---:|---:|---:|
| B07 | 3 | 3 | 3 |
| B08 | 3 | **4** | 3 |
| B09 | 4 | 4 | 4 |
| B34 | 12 | 12 | **13** |
| B35 | 13 | 13 | 13 |
| B50 | 14 | 14 | 14 |
| B56 | 16 | 16 | 16 |
| B57 | 17 | 17 | 17 |
| B65 through B101 | 18 | 18 | 18 |

**No single permanent plan hits all 95 individual minima. If one stage may have one extra slot, a permanent plan exists exactly when that stage is B08 or B34.** Both choices open the next slot one study early. Three and four marks both take two bits. Twelve and thirteen both take four. The minimum fixed-width bit cost can be met at every stage.

## The obstruction you can check by hand

Suppose you spend just the individual minimum at B08 and B34.

1. At B08, B03 and B04 already need different marks. B06 and B08 each conflict with both of them. With three marks available, **B06 and B08 have to match**.
2. At B34, twelve modules share ExactLaw and occupy every slot. B35 and B44 also carry ExactLaw. They must both avoid the first twelve slots and each other.
3. Take the following fifteen modules in the first fifty.

```text
03 04 08 16 23 24 26 28 33 34 35 42 44 47 50
```

There are 105 pairs. **99** directly share a name. **Two** more are forced apart because B08 inherited B06’s mark. B06 conflicts with B47 through LowerLaw and with B50 through EmptyLaw. **Four** more pair B35 with B24, B26, B28 or B34. B35 has to avoid the first twelve slots while each earlier module must use one. That accounts for every pair. Try any of the 105 [in the desk](index.html#budget) under “Why can’t we wait until B50?”

Fifteen mutually distinct marks will not fit in fourteen slots. An exception at B50 itself would still need the fifteenth slot at B51, which has a fourteen-slot minimum too. So the single exception has to come at B08 or B34. The two constructions establish sufficiency. The argument uses no claim that greedy coloring or a failed search finds the minimum.

## When the books travel

For the two displayed constructions, the programs count 2,251 reports per book. The books recognize 1,839 slips in common. Of those, 1,780 point to the same module and **59** point to different modules. Each book has 412 other slips only it recognizes. All 77 original reports survive unchanged. The two programs agree about the disagreements.

These are exact counts for two particular plans. They are neither error probabilities nor a lower bound over all pairs of plans. Each conflict needs one further binary distinction if A and B are the only possible books and no other evidence is available. See the [test for Engineering](ENGINEERING.md).

## Unresolved

Do any two equally economical plans, one spending early at B08 and one at B34, have to conflict on a shared message? Could all their differences land on messages only one plan admits? The answer would determine whether a mismatched reader could always fail visibly instead.
