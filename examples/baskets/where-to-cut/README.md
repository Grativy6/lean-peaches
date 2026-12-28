# The Divider Bench · Where to cut

[Try five rows](index.html) · [Inspect 301 decisions](trace.html) · [Challenge a stamp at 42](index.html#bench) · [Plan any split](index.html#planner) · [Proof trail](index.html#trail) · [Run a suite](ENGINEERING.md) · [Replay](MAP.md)

## Human notes

27 December 2026. Chris Pang turned the Orchard Key and kept the forward numbering at B101. Hearthline on Dust followed the longer-list question from [One step away](../one-step-away/README.md). This is a local companion to the existing grants and invoice studies. All invoice amounts come from fictional workshop examples. The B22 card carries the working title “Where to cut”. Room A’s [Gen 1 #097](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/097.md) also asks how the meaning of a bit affects what a reader can infer. This is a reading connection only. The two studies have separate questions and proof histories.

## One list, two assignments

A buyer has five references to invoice lines, in order.

**Plate · Weld · Finish · Plate · Weld**

Each office has its own book of three quotes. It wants to know whether every quote in that book disagrees with something in its own parcel. A repeated reference checks the same line again.

| Invoice line | Amount | [Singles](../which-quote/example.tsv) rejects | [Triangle](../no-shorter-list/triangle.tsv) rejects |
|---|---:|---|---|
| Plate | 450 | A | A, B |
| Weld | 320 | B | A, C |
| Finish | 140 | C | B, C |

The singles book needs all three distinct lines. The triangle book needs any two. Each gets a plate and a weld in either successful split. The finish has to go to the singles reviewer.

| Divider after | Singles first | Triangle first |
|---|---|---|
| 0 or 1 | Fail | Fail |
| 2 | Fail | Pass |
| 3 | Pass | Fail |
| 4 or 5 | Fail | Fail |

The courier can mark the position before the divider disappears. The receiver still gets the entire ordered list. If the order is known in advance, one bit suffices. Stamp whether the cut is after row 3 for singles first, or row 2 for triangle first. When the decision about order happens **after** stamping, the same mark must support either question. Cuts 2 and 3 each need a mark of their own. The other four positions may share a third. That takes two fixed-width bits.

This one list is a complete test of that stamp. Any position mark that faithfully separates the outcomes in both columns supports every ordered list of length five for these two books. Each recipient still has to inspect the relevant lines. This last distinction is [proved for the specific list](Five.terms).

## The exact price for two reviewers

Each side has a test. It passes once its evidence suffices. In the model, retaining every relevant symbol from a passing parcel preserves a pass, regardless of order, multiplicity or added rows. Each side has a neutral symbol that can be ignored. The two neutral symbols can differ. There is a shortest passing list on each side. Write a and b for the two positive minimum lengths, and m for the total length. A cut at i gives the first i records to the first side and the rest to the second.

The task is to decide whether **both halves pass**. The mark is a deterministic function of cut position alone. It must work on every admissible list of this length. The decoder sees the actual list, knows the applicable tests and receives a truthful mark. No mark can represent a promise the cut was recorded faithfully in the first place.

### Which cuts could work?

Cuts before a are too early. Cuts after m − b are too late. For one fixed list, a working split stays good as the first parcel grows until the second parcel loses something essential. The entire set of winning cuts is an interval, possibly empty.

Every interval [p,q] in that range can occur. Start with p − a neutral entries, then a shortest passing first list. Fill q − p positions with neutral entries. Add a shortest passing second list, then pad the remaining m − q − b positions with its neutral entries. A cut before p leaves the first side short after removing blanks. A cut after q does the same to the second side. Between them both complete witnesses survive. A list of first-side blanks alone gives no passing cut.

This provides an adversary for any viable position i. Take p = q = i. No other cut passes that same example.

### Which marks are sufficient?

Put r = max(0, m + 1 − a − b), the number of viable positions. **Exactly r + 1 marks suffice.** Each viable cut needs a mark different from every other cut, by the singleton example above. All positions that are too early or too late can share one mark. At least one such position exists because both costs are positive. When r is zero a constant mark takes zero bits.

With b₀ bits, the exact criterion is r + 1 ≤ 2^b₀. The lower bound uses the original capacity argument from [One test, two names](../which-quote/lean/pinned/RunNames.lean), imported through the pinned RunNames source. The upper bound numbers the viable cuts and keeps zero for the rest.

If the assignment is chosen afterward, the decoder learns which assignment applies. The tag must separate every position viable in **either** order. The two viable intervals have the same length and their starts differ by |a − b|. The exact mark count becomes

~~~text
1 + r + min(r, |a − b|).
~~~

The same mark rules transfer between different tests with the same two prices. In particular, two offices reserving at most one credit on seven flags and two offices checking fifteen dedicated quote discrepancies need exactly the same position distinctions. The two readers check different content.

## How many examples can catch every bad mark?

An example is an entire list tested at every possible cut, with the two tests in a fixed order. Write the correct pass or fail outcome as one bit per cut. Stack the examples in a table, one row per list. A stamp fails the test if it assigns the same mark to different answers on any example.

A test suite catches every insufficient stamp precisely when **each viable position has a column distinct from every other position**. If two such columns collide, start with an optimal stamp and redirect a viable position to the other column's mark. The resulting stamp uses no extra space and passes every supplied test. The singleton example at that position exposes it. The [desk](index.html#bench) lets you save that challenge.

For r > 0, the minimum number of lists is **ceil((r + 1)/2)**. When r = 0 no lists are required.

- Walk from the last too-early cut through all r viable ones to the first too-late cut. At least one bit must change at each of the r + 1 boundaries. Each test is an interval and can switch on and off at most once each. In the proofs, each boundary is assigned one test and its direction of change. Those assignments must all differ.
- Let n be the proposed number of lists with 2n ≥ r + 1. Start interval j at a + j, give it n positions and clip its end to m − b, for j from 0 to n − 1. A start beyond the band gives an empty test. In the first n positions new tests switch on one by one. After that, the earliest surviving test advances one position at a time. Each viable column is unique and nonempty. The construction above realizes each interval by a real list.

The theorem quantifies over position stamps. It assumes correct reference answers, a stable stamp and full testing at every cut of each example. It does not bound the work to validate an arbitrary program, a dishonest device, or a stamp that reads the row contents.

## Forty-two records

The grant application has a = b = 15. At m = 42 the viable cuts run from 15 through 27. Four bits can name the 14 cases. Seven lists suffice to check every candidate stamp against the correct distinctions.

| Test pattern | Boundaries seen | Distinct columns, outside included | Result |
|---|---:|---:|---|
| Singleton tests at 15, 17, 19, 21, 23, 25, 27 | 14 | 8 | Misses cut 16 masquerading as 0 |
| Sliding windows [15,21] through [21,27] | 14 | 14 | Complete |
| Repeat the first sliding list in place of the last | 12 | 12 | Misses cut 20 masquerading as 21 |

Seven interval tests can supply exactly fourteen endpoints. To distinguish the required columns, each of the fourteen boundaries must be used exactly once. Pairing those boundaries, ignoring the order of the tests and the choice of lists realizing each interval, gives 135,135 designs. The [two searches](cards/B22/CRAB-APPLES.md) agree that **38,232** distinguish every required case. This count and the distribution by distinct columns are finite checks. The minimum and its sharpness are theorems.

## Run the trap

Open [the trace viewer](trace.html) with the program that sends cut 16 as cut 0. It gets all 301 decisions right on the seven tests watching every boundary. Change to **Sliding tests**. The very same program misses two decisions. Switch to **Let the first row change the mark**. Every answer is right again, but the recorded symbol now depends on more than position. [See the software controls](ENGINEERING.md#read-the-second-signal).

## Unresolved

The suite counts a full sweep of every cut as one example. If the device charges for individual observations, what is the least work that still detects every insufficient deterministic position stamp?
