# What can one answer tell us?

[Interactive interview](index.html) · [Proofs](MAP.md) · [Readers](CRAB-APPLES.md)

## Five possible centers

In pool 447 the three labels that everybody always shares are X2, X4 and X6. The remaining five are X1, X3, X5, X8 and X9. For this example call them 0, 1, 2, 3 and 4 in that order. Each person sees the shared three and a pair of those five. One label occurs in all four pairs. Knowing that label identifies the team.

For instance, with center 1 the pairs are 01, 12, 13 and 14. With center 0 they are 01, 02, 03 and 04. Both teams include 01. This works for any two distinct centers i and j. Their common record is ij. In every five-way pool, take the candidates in the public roster order. The four-question plan works with those same five indices.

## A question that may eliminate nobody

Take any first question about one seat, including any complicated Boolean test of that row. The holder of any row can sit there.

- If every team can answer yes in some seating, a yes leaves all five teams.
- Otherwise some team always answers no. Its shared record with any other team also allows that other team to answer no. A no leaves all five.

The remaining tree must have at least five leaves. Two more answers allow at most four. Thus three questions can never guarantee recovery. The first reply can still change which row assignments are possible and which question to ask next.

## A complete four-question strategy

Use the following yes sets. The person checks whether their own unordered pair belongs to the named set. The inspector never sees the pair.

| Test | Yes for |
|---|---|
| F | 01, 02, 03, 04, 12 |
| P | 01, 02, 03, 04 |
| L | 01, 02, 12 |
| S | 13, 14 |
| T | 03, 04 |
| M | 03, 13, 14, 23, 24 |
| R | 03, 13, 23 |
| V | 13, 23 |
| J | 03 |

Read the replies so far as a binary prefix. A 1 means yes. A number in the last two columns is the final shared label index.

| Prefix | Ask | Yes | No |
|---|---|---|---|
| Empty | A about F | continue | continue |
| 1 | B about F | continue | continue |
| 0 | B about M | continue | continue |
| 11 | C about P | 0 | continue |
| 10 | A about T | continue | continue |
| 01 | C about L | continue | continue |
| 00 | B about L | continue | continue |
| 110 | C about S | 1 | 2 |
| 101 | A about J | 3 | 4 |
| 100 | B about S | 1 | 2 |
| 011 or 001 | A about S | 1 | 2 |
| 010 | B about R | 3 | 4 |
| 000 | A about V | 3 | 4 |

The formal tree encodes ij as 2^i + 2^j. Each question only checks the person’s record against the five known cores. The inspector needs no secret choice of test. Both provers verify the tree on every ordered triple of distinct rows of every team and prove the fourth seat cannot affect the result. The numerical comparison also enumerates all 2,304 full seatings, including the unique pools.

## The price of a public transcript

Fix the actual team. Call it quiet if changing seats leaves its entire ordered sequence of public answers unchanged. For two quiet teams sharing a record, seat that record at the first person questioned in both experiments. They give the same first answer. Quietness means that answer is forced on every seating of both teams. On that branch both teams are still quiet. Repeat through the finite tree. The leaf gives the same output, so an exact interview cannot do this for two distinct teams.

Every pair of candidates in a pool shares a record. At most one candidate can be quiet. The first candidate in every five-way pool always answers 111 in this tree. The bound is sharp.

For center 1, the seats 01, 12, 13, 14 give 1101. The order 13, 12, 01, 14 gives 0011. Both decode to 1. Each excludes seatings still possible under the other. The experiment counts how many possibilities survive each prefix.

This result concerns a full, public transcript of deterministic single-record replies. It imposes no claim about an interface that keeps those replies private and releases only a separately authorized result.
