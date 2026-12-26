# How many orders fit?

[Explore the schedules](index.html) · [Fictional price sheet](visible.tsv) · [Receipt for schedule 11](examples/demo/review.json) · [Proof map](MAP.md)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer has the original comparisons, the surviving quotes and a log listing the omissions in order. The log leaves out the times the team decided to keep a quote. We count schedules compatible with those records under one declared rule.

## Start with the buyer

The review asks whether one quote matches all the selected items. Try to remove each quote once. If removing it would lose the last match on any allowed test, keep it. Initially the buyer may inspect one item at a time.

| Quote | Matches | Ending requested |
| --- | --- | --- |
| A | Plate | Keep |
| B | Cut | Keep |
| C | Finish and delivery | Keep |
| D | Plate and cut | Omit |
| E | Plate and delivery | Omit |

Suppose the omission log says **D then E**. A cannot be kept until D and E are gone. B can stay as soon as D goes. C already has finish to itself.

1. Start with D, E. A has **one** slot, after E.
2. In D, E, A there are **three** slots after D where B can go.
3. C can go anywhere, giving **five** choices.

That gives **1 × 3 × 5 = 15** schedules. Reverse only the omission log. B must now wait for both omissions too. The count falls to **1 × 2 × 5 = 10**.

Together those logs account for 25 of the 120 orders. The remaining 95 have other endings. Try **Inspect a pair**. Now D owns plate with cut. There is no order that could remove it. Under **Six stay**, each quote owns its pair from the beginning. All 720 schedules work.

## How the count is earned

First check that every originally positive test has a survivor and that every survivor is the sole remaining match on at least one permitted test. If either fails the count is zero. Otherwise fix the ordered list of b omissions.

Replay just those omissions. For each survivor record the smallest number of omissions after which it has a sole match. Call that its wait. It remains eligible forever after that point. Inserting the survivor decisions does not remove them, so the waits completely describe which interleavings work.

Sort the n survivors in **decreasing** order of wait. Break ties consistently. For survivor j, starting with j = 0, call the wait h[j]. The available slots number

**b + j + 1 − h[j]**.

The first h[j] positions must contain the first h[j] omissions, because every previously inserted survivor needed at least that many omissions. Every slot after that prefix is legal. Multiply the widths to get the exact count. Remove survivors in reverse insertion order to recover each slot, proving no schedule was counted twice.

Order matters in the calculation too. With one omission and waits zero then one, inserting the unrestricted survivor first appears to give four schedules. The first slot can push the omission later and invalidate a choice for the second survivor. Only three schedules work. Both proof systems include this failed shortcut.

## Look up one order

In the default example select ID **11**. Schedule IDs start at zero. The program displays D, C, E, A, B. Enter **4,3,5,1,2** in the lookup field. Try changing it to **1,2,3,4,5**. The omissions still appear in the right order but A is tested before it can earn its place.

The receipt below binds the exact visible sheet and label. The second line requests the reversed sequence. The [map](MAP.md) lists tools and replay instructions.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --omit 4,5 --pick 11 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 1 --omit 5,4 --pick 9 --save reversed
~~~

Use a dash to request no omissions. Leave off `--pick` for the first, middle and last label where they exist. A zero count has its own impossibility proof. The formal proofs establish which schedules would work, conditional on the supplied binary comparisons, distinct quote labels, cap and order. Neither the count nor an index says what a person did, or how likely any choice was.

## Unresolved

If the log keeps the names but drops the order, can we count all compatible histories without trying every ordering of the omissions? Is there a local explanation for why reversing D and E changes the count?
