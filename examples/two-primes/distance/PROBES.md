# Which measurements matter?

[Play Four threads](index.html) · [The distance rule](README.md#the-midpoint-rule) · [Source map](MAP.md)

Seven old names are written around the dial. Their actual positions lie on a **line**, in the given order. Each position is its name plus an unknown nonnegative multiple of 1463. Assume $a=d(10,13)<b=d(90,94)<c=d(10,40)$ and write $D=d(10,94)$. We have the old prime signals for free. A probe returns the **exact distance** between any chosen pair of names.

The reader wants to know when keeping only the trips through 13 and 90 first gives a wrong verdict about the second visit, allowing “never” as an answer.

## Two questions, two prices

- To know **whether**, measure 10 to 40 and 40 to 94. The 40 side must be closer to 10 for a failure to occur.
- To know **when**, add 13 to 40 and 90 to 94. Because order is known we can now recover $a,b,c,D$ and apply the [floor rule](README.md#the-midpoint-rule). When the first two distances already rule out a loss, stop early.

More generally, any connected chain of measured pairs gives the distance between its ends by adding or subtracting according to order. For whether, connect 10, 40 and 94. For when, connect those three and 13 and 90. A link through a spare name also works. It may cost you an extra measurement.

## Why fewer can fail

Let the answers be those of the following line. The lap number is how many times 1463 was added to the name.

| Name | 10 | 13 | 40 | 41 | 52 | 90 | 94 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Laps | 0 | 2 | 10 | 13 | 15 | 16 | 20 |
| Actual position | 10 | 2939 | 14670 | 19060 | 21997 | 23498 | 29354 |

Here $a=2929$, $b=5856$, $c=14660$, $D=29344$. The first error occurs at **eight** switches. There are just 24 units of room in $D-2c$.

Draw a thread for each measurement. Take a connected piece away from 10 containing one or more of the four other relevant names. Move **every name in that piece** by one lap. Move backward if the piece contains 94 without 40, forward otherwise. No measured length changes. The gaps leave enough room for the order and the stated inequalities to survive. So do the prime signals.

| Relevant names that moved | New first error |
|---|---:|
| 40 or 94 or both, with any others | Never |
| 13 alone | 14 |
| 90 alone | 16 |
| 13 and 90 | 20,536 |

For instance, moving 13 and 90 shrinks $b-a$ from 2927 to **1**. Now the price advantage comes in one unit per leg. The two spare names 41 and 52 may travel with that piece without changing any entry in the table.

One probe cannot join three names. Three probes cannot join five. Even a reader who chooses each next pair after seeing earlier answers gets the same replies on both lines and therefore follows the same path. So **two and four are the sharp worst cases** for this measurement rule. An oracle for the midpoint comparison itself would be a different game.

## What was checked

The [Lean lower bound, line 146](Laps.lean) needs only the four movable relevant names. Try all 16 ways to flag them. Three questions have just eight possible patterns of whether their endpoints carry different flags. Two flag assignments agree on this pattern. Move the names where the assignments differ. Each measured pair then moves together or stays together. The replies still agree to the last unit. The same argument with two flags defeats a single question about whether. [Signals retained, line 35](SevenStops.lean)

The [game](index.html) also lets the spare names travel with the other four. Its 61 layouts are the reference and 60 edits, enough to witness every missing connection on that reference. [Independent check](check.py) considers all 7,547 sets of up to four distinct measurements. Exactly three two-edge sets settle whether and 125 four-edge sets settle when. The latter are precisely the trees connecting the five required names. The game shows particular alternative lines. The proof supplies the guarantee beyond those examples.
