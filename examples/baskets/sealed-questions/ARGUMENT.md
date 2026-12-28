# Two questions on one public card

[Experiment](index.html) · [Formal map](MAP.md) · [Readers](CRAB-APPLES.md)

## The pair in each record

In pool 447, everyone sees X2, X4 and X6. Each also sees two labels among X1, X3, X5, X8 and X9. Call those candidates 0 through 4 in order. One candidate appears on every row. Each of the other four appears once. If 1 is shared, the four records carry 01, 12, 13 and 14 in some order. Identifying the shared candidate reconstructs the team.

The earlier census gives 16 pools of this kind. Every one has the same ten-pair structure. There are 24 assignments of the records to seats per team.

## Six suffice

Print this lookup table in advance. The digits on the left are candidate indices. The digits on the right answer the two tests.

| Candidate pair | Reply card |
|---|---|
| 01, 12, 14 | 00 |
| 02, 03 | 01 |
| 04, 24 | 10 |
| 13, 23, 34 | 11 |

Everyone sends the first digit. C and D also send the second. The six positions on the sheet are A1 B1 C1 D1 C2 D2. No response enters a question.

| Shared candidate | Four local codes before seating | First-digit ones |
|---|---|---:|
| 0 | 00, 01, 01, 10 | 1 |
| 1 | 00, 00, 11, 00 | 1 |
| 2 | 01, 00, 11, 10 | 2 |
| 3 | 01, 11, 11, 11 | 3 |
| 4 | 10, 00, 10, 11 | 3 |

Two yeses settle candidate 2. With one yes, candidate 1 has matching digits at every seat, while candidate 0 has only one such seat. Test whether C and D both have matching digits. With three yeses, candidate 3 has a second digit of one everywhere, while candidate 4 has that digit at only one seat. Test whether C and D both report one on their second question.

## Why five fail

Some seat receives at least two of any five questions. Give the receiver that person's entire record for free. It determines every answer from that seat, leaving at most three fixed bits from the other people. Shorter sheets obey the same bound. Repeats are allowed.

Even this more generous arrangement can fail. The obstruction uses three pairs of histories. Within each pair the teams differ, but the disclosed record and the first two extra answers agree. Look at what the third extra question would need to do.

| Histories to distinguish | Required inequality for the final test |
|---|---|
| First pair | answer on row P differs from answer on row Q |
| Second pair | answer on row Q differs from answer on row R |
| Third pair | answer on row R differs from answer on row P |

That is a triangle. Two values cannot color its three vertices with different colors at both ends of every edge. The last question is the same on all three comparisons because the wording was fixed. The earlier answers only have to agree **within** each comparison.

## How the witnesses cover every test

Normalize the disclosed seat to zero and the first other seat to one. The three other queries then have one of five patterns up to renaming, 111, 112, 121, 122 or 123. This covers three repeated questions, mixed repetitions and three different speakers.

Every test on a local record colors ten pairs with two colors. The [certificate](examples/triangles.json) has 147 opening groups covering all first colorings. For each group, a checked renaming maps the common-color pairs to one of five shapes. The next table selects a triangle for each shape, seat pattern and second coloring. The 247 stored triangles need no particular final question. Both provers check every link against the 120 possible seatings, the disclosed-row equality, the two agreement constraints and the three closing inequalities.

[Python](data.py) separately checks the tables using all 1,024 colorings per cover. [Rust](reader/interview.rs) starts directly from the 360 pairs of different teams with identical disclosed records. Up to permuting the five candidates and complementing answers it has eighteen first tests, 512 second tests and five seat patterns. In each of the 46,080 combinations the remaining conflict graph contains a triangle. The two readers share the public model and the six-reply construction.

The 48 reachable six-bit words per ambiguous pool are a separate finite observation. A five-bit message cannot encode all 48 words, but the receiver only needs the team. Counting those words would not rule out a better five-question scheme. That is why the triangle argument matters.
