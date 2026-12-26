# One row away

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Open the courier’s view](index.html) · [Proof map](MAP.md) · [Paired statements](common/Fingerprint.terms) · [Rust reader](rust/fingerprint.rs)

## Human notes

Two offices split service credits according to a table. The analyst inside the office can see the entries. A courier sees the labels on the rows that travel, with the values covered. **Can the choice of rows disclose the rule?**

Open the example. Select **Row count**. There are 10 possible rules. Select **+ Labels**. Two survive. Select **+ One value**. Exactly one remains. Without changing a label or a number, switch **Shortest adequate list** to **Enough rows to recover the rule**. Now there are **62,435** possibilities.

Ask whoever made the list how they selected its rows. Knowing that selection process may tell a reader more than anyone intended.

## One package, three promises

Each of five named receipts contributes a credit. A row gives office A’s grant for one nonempty subset. B gets the balance. Both grants must be nondecreasing as receipts are added, and the empty view is fixed at zero. This is the exact two-office model with delayed views. It gives 31 nonempty rows and 395,094 valid full policies.

The courier sees 27 rows. The four missing labels are the pairs 1+2, 1+3, 1+4 and 1+5. If we expose one value, we show that receipt 1 alone gives its credit to A. The counts below use these observations in order.

| Established about the sender | Size only | Size and labels | Add one value |
| --- | ---: | ---: | ---: |
| Could send any subset | 395,094 | 395,094 | 197,547 |
| Selected rows and their values suffice | 395,092 | 124,870 | 62,435 |
| Selected the shortest sufficient list for that policy | 10 | 2 | 1 |

Sufficiency means **the analyst with every transmitted value** can reconstruct the rule among all valid policies. Minimality is measured against that same test. Only then does the courier get to use what they know about selection. These are counts of compatible policies. No frequencies of real selections, secrecy standard or authorization to disclose are assumed.

For the short-list example the answer is wonderfully small. Split every group evenly. Give B the odd leftover, except when receipt 1 is alone. That credit goes to A. Switching the office on the revealed value reverses every odd split. The rule that would give A every single credit also agrees with the one value and permits this list as a sufficient handoff. Its true minimum is far smaller.

## What both proofs establish

For n ≥ 2, the largest possible shortest list uses every nonempty row. The next largest uses exactly 2ⁿ − n. The earlier square argument in the pinned Roof module gives that gap. The new result classifies **every** policy at the second number.

1. Choose one office for every odd leftover. Split even subsets equally.
2. Reverse the grant on exactly one singleton, keeping every other row fixed.

Every such change works and every second-place policy has that form. The omitted rows are the empty view and all pairs containing the exceptional receipt. The empty view never needs to travel.

For n ≥ 3 the missing pairs identify that receipt uniquely. Exchanging offices preserves exactly those labels. The two rules disagree on every singleton, so **any one** singleton answer suffices and zero cannot. Hence there are 2n different second-place policies, in n pairs. At n = 2 the two opposite choices of exceptional endpoint and office describe the very same table. There are two distinct rules, one omission pattern. This count is a short consequence of the classification, uniqueness and explicit duplicate laws.

At n = 17 the strongest promise brings 131,055 rows down to 34 candidate rules before any row label is visible. The missing pairs reduce that to two. The final bit still belongs to the sender.

## Why it works

Use signed height A minus B. Adding a receipt changes height by exactly one step up or down. The proofs add n to every height so the calculation fits natural numbers.

A view with one higher and one lower neighbor is forced. A nonempty view with all neighbors on one side can be changed by itself. The pinned recovery result shows that observing all individually changeable rows suffices, even against coordinated edits. Thus on a second-place policy there are exactly n spare views, including the empty view.

A nonempty spare view is a bend, with steps going both ways. The opposite corner across an up/down square has the starting height and is also a bend. Hold one up edge and one down edge fixed, and pair each other edge with one of opposite sign. Counting the starting corner gives n distinct bends. No spare can fall outside that set. The root, which is always spare, must therefore be a bend too.

At the root, suppose at least two edges rose and at least two fell. The up/down pair that avoids both fixed edges would give an extra bend. There is no room. Thus one singleton goes against every other singleton. All n spare views are accounted for by the root and the pairs containing this singleton.

On the face excluding that receipt, every nonempty vertex is now a strict extremum. Along any chain of additions, the steps after the first must alternate. All first steps have the same sign. Each nonempty vertex on that face then forces the value across the exceptional edge as well. Only the exceptional singleton itself takes the reversed value. For the converse, the explicit formula puts bends exactly one edge away from that singleton.

## Challenge the claim

Try reading only the count and assuming a minimum. A sender who always sends the same fixed list can make that inference false. The reader explicitly asks for the shortest-list promise. It checks the shape of an omission list. It has no independent access to the sender’s selection procedure.

- The proof is general. The three-column census is finite through five receipts, with all coupled possibilities represented by complete policies.
- A known adequate selection already forces a shortest one in this particular two-receipt example. It leaves 14 possibilities at three, 318 at four and 124,870 at five before opening a value.
- Exchanging the named desks pairs every compatible rule with one giving the opposite answer on each singleton. This explains why **every** last column is half of the middle one.

## Unresolved

If one row label is absent from a record of the selection, how often can a reader still recover the exceptional receipt? A missing label, a mistaken label and an additional unmarked row describe different observations.
