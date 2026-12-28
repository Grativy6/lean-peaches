# Why four slots fail

[Run the experiment](index.html) · [Formal map](MAP.md) · [Computation card](CRAB-APPLES.md)

## Five possible teams, ten possible local records

Start in pool 447. Every person sees X2, X4 and X6. Five candidates remain, X1, X3, X5, X8 and X9. Call them 0 through 4 in that order. Each person sees exactly two candidates.

If 1 is common, the four people hold 01, 12, 13 and 14. If 0 is common, they hold 01, 02, 03 and 04. The same rule gives all five possible teams. Whichever candidate is common, the four records are exactly the four pairs touching it. Each team can sit in 24 orders, so we have 120 possible histories.

All sixteen ambiguous pools admit this description. The proof checks the correspondence to the original roster, including all four records per team. The construction works even when we permute the five names and the four seats.

## A question is a coloring

A question to one person divides the ten possible pairs into those answering yes and those answering no. There are 1,024 possible divisions when yes and no are distinguished. A test can be different at every node of the interview.

The lower bound needs a way to defeat an arbitrary test. Suppose a list of groups of pairs has this property. However the ten pairs are colored, some group lies entirely in one color. For that group the interviewer has to follow a single branch, even if they prepared different follow-ups for every earlier answer.

A miniature example uses the three groups {01,02}, {02,03}, {01,03}. At least two of 01, 02 and 03 give the same answer. So at least one of the groups remains together. This is the role of `ColorCover.cover_law`. The actual groups are in [the atlas](examples/barriers.json).

## Where the fourth reply runs out

Work backward. At the last question either of these situations defeats any wording.

- Two different teams have a surviving seating in which the scheduled person holds the same pair. They must give the same answer.
- Three different teams still have possible seatings. A binary answer leaves at least two on one side.

A terminal witness gives concrete seatings with one of these properties. For the preceding question, collect groups of local pairs such that keeping any one group together preserves a terminal witness. Verify that this list covers every coloring. Apply the same argument to the second question and then to the first. At every stage the witnesses are checked against **all previous constraints at once**. Using a different seating to justify each past answer would invalidate the argument.

The order matters because the final comparison uses a particular seat. If the interviewer may change the seat later, a conflict witnessed at B may disappear at C.

## The finite part of the proof

The four slots have 256 possible speaker lists, or 15 patterns after renaming the seats by order of first appearance. For example, D C D D becomes A B A A. Every short schedule can be padded after its leaf, so it suffices to exclude four slots.

The atlas has two opening tables. If slot two repeats the first speaker, use the first table. Otherwise use the second. After choosing a group that survived question one, rename the five candidate labels using the provided permutation. The matching seat pattern selects the remaining groups. The proof checks each renaming, both opening covers, all schedule reductions, 60 first-stage cases, 310 second-stage cases and 890 final witnesses. These are certificate entries. They can reuse histories.

The Rust reader takes a separate route. For the first reply some color class has at least five pairs. Restrict it to five. Of the 252 five-pair subsets, six shapes remain after relabeling. For each shape and each of the fifteen seat patterns, Rust searches the second and third tests, checking both branches. One remaining reply succeeds exactly when there is already one team or when there are two and the final speaker’s possible records for them are disjoint. No shape and pattern can guarantee success. Python instead checks the covers and individual conflicts directly.

## Where the fifth reply goes

Use A A A A B. The first four answers determine A’s pair. The final speaker distinguishes its two endpoints, since no two people on that team can hold the same pair. The receiver now knows the common label and can reconstruct the unordered team. This protocol works even if the five slots are reserved before seeing the public pool.

This experiment allows the last question to depend on A’s answers. Its reply count alone makes no guarantee about confidentiality, physical time or the cost of sending the questions.
