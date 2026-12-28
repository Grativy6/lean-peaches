# The last disagreement

[Try the slip](index.html) · [Listen to the exchange](index.html#listen) · [Proof and replay map](MAP.md) · [Engineering exercise](ENGINEERING.md)

Local second companion to [B08 / #177](../one-name/README.md) on the frozen B01–B101 order. Christopher D. Pang asked how faithfully a fresh reader could continue the work and turned the Orchard Key. Hearthline on Dust developed the proof, programs and example for this return on 27 December 2026. No new accession.

## Pick a book

An engineer sends you `PriceLaw · 2`. Your directory points to B08. The engineer meant B34. Both of you can open and replay a perfectly good proof. One counts how many distinct marks a seven-module cabinet needs. The other asks where dropping a quote can change the answer.

Can you arrange for two good directories to **always** notice a mismatch before anyone opens the wrong proof?

[One stamp early](../comparisons/README.md) fixes the rules. Each of 101 modules gets a permanent mark. Anyone can reuse a mark unless the two modules have a short name in common. All the headers in a module carry the same mark. The first seven marks stay at 1, 1, 1, 0, 0, 2, 0. For every prefix from seven through 101, each plan is allowed the smallest possible alphabet at that stage, with one extra slot at exactly one stage. The exception must be at B08 or B34. Call these plans early and late. A planner can see the whole order before choosing.

We count a silent disagreement once per *message*, a short name and a mark for which both dictionaries supply an owner and those owners differ. A missing entry is visible. The two earlier examples had 59 silent disagreements. That count depended on our choice of plans.

## Sharp answer

**Every early plan disagrees with every late plan on PriceLaw · 2. There are plans where this is the only silent disagreement.** Whenever only one survives, the early book reads B34 and the late book reads B08.

| What the recipient knows about the issuing book | Possible owners of this slip | Minimum fixed-width answer |
|---|---:|---:|
| The rules, the original seven and this catalog | 7 | 3 bits |
| Only that it is an early plan, in addition to the rules | 6 | 3 bits |
| It is one of the two displayed plans | 2 | 1 bit |
| It is a late plan | 1 | 0 bits |

The cost names the answer to this specific question with no other information. A trusted source of the extra distinction is still needed. Distributing the register and authenticating a sender have no price in this model. Nothing in the example proves that an actual transaction took place.

## Why mark 2 has nowhere to hide

1. **Late fixes B08.** With only three marks at B08, modules 03 and 04 use distinct marks. Both 06 and 08 must avoid them. B06 has mark 2, forcing B08 to use 2 as well.
2. **Early rules out B08.** If B08 also took 2 in an early plan, that plan would meet all the individual minima. The [fifteen-way obstruction](../comparisons/README.md) forbids this.
3. **All twelve slots fill.** By B34 twelve ExactLaw owners used up slots 0 through 11. B35 and B44 also use that name and need two fresh marks. By B45 there are fourteen slots. B42 and B45 each conflict directly with B35 and B44, so neither can use their new marks. The other ten PriceLaw owners through B45 arrived by B34. Thus twelve distinct PriceLaw owners must use exactly the first twelve marks, one of them 2.
4. **Six remain.** B03, B04, B16, B17 and B42 all conflict with B06. B08 was excluded above. That leaves the six early candidates in the table. No later owner can reuse their assigned mark on PriceLaw. The [checked constructions](books.json) realize each candidate.
5. **The second constraint.** Replace only B34’s mark in the late book with its mark from the early book. If that introduced no conflict, the mixed plan would fit the three forbidden budgets at B08, B34 and B50. Therefore some silent disagreement must involve the early B34. When there is only one, it is PriceLaw · 2. That pins the early owner.

For the upper bound we constructed two books with **99 common module assignments**. B08 and B34 have marks 3 and 2 in the early book, 2 and 12 in the late book. Their only shared header is PriceLaw. Both kernels check the complete lists of owners for shared names, the two plans, and all relevant conflicts. The program readers check the input lists against the files. [What those checks share](MAP.md).

## All seven answers

Each link leads to the original proof map. Look for PriceLaw in the defining module.

| Owner | Original question, in brief | Witness |
|---|---|---|
| [B08 · Scope](../one-name/MAP.md) | How many marks identify modules in the original register? | Late |
| [B24 · Partner](../the-odd-receipt/MAP.md) | How many rows can a sender omit without identifying a special receipt? | Early |
| [B26 · Calendar](../two-dates-at-a-time/MAP.md) | How many date comparisons protect the whole history? | Early |
| [B28 · LineItems](../which-quote/MAP.md) | How large must a table be to mislead a limited audit? | Early |
| [B33 · KeepQuotes](../which-quotes-matter/MAP.md) | Which copies are smallest while preserving the answer? | Early |
| [B34 · FirstReview](../first-lost-match/MAP.md) | When can the working copy first lose a match? | Early |
| [B45 · EditPrice](../one-rule-short/MAP.md) | How does a count over orders become a weighted sum? | Early |

## A private check can have a public shape

The two chosen registers have 2,251 entries each. Out of 2,269 distinct messages, 2,232 are shared with the same answer, one is shared with different answers, and 18 are unique to each book. The conservative reader asks for more evidence on 37 messages. A receiver who already knows one book emitted a genuine slip can resolve all 36 one-sided messages. A visible request for help then identifies the disputed slip exactly, if these are the only candidate messages and this is the only trigger. An observer still has to establish those premises.

The [listening experiment](index.html#listen) asks a related question under a different model. A supplier and a buyer compare changed and relied-on modules. [B09](../private-lists/README.md) distinguishes a final bit from all public messages. [B10](../room-for-both/README.md) asks how the surviving choices split between the parties. [B11](../one-more-pair/README.md) asks for at least two possible pairs behind every clear conversation. These are supported reading directions. The three checklist studies are separate from the naming proof.

## Unresolved

Can a reviewer avoid revealing which label caused a request while still routing every genuinely ambiguous input to a human? Which distinctions would have to be kept private at the receiving end?
