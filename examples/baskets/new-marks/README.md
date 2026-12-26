# Can we save the extra bit?

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the comparison](index.html) · [Proof map](MAP.md) · [Common contract](common/Palette.terms) · [Rust reader](rust/desk.rs)

## Human notes

A service desk wants to keep its old one-bit displays while replacing the side record used for recovery. Can a clever new layout avoid adding a bit?

**No.** For 17 types of part the side record alone needs exactly 196,608 possible values if the entire side record can arrive as one piece. That costs 18 bits beside the original 17. Keeping the lower 17 would give only 131,072 choices. If even single bits can come from different versions, 18 still suffice with a different design.

## What the buyer must specify

Every part has been used zero, one or two times. Its old flag says exactly “used once.” Choose one side mark deterministically for each completed register. The same mark may name multiple ledgers if their old flags distinguish them. Every valid ledger must be readable. There is no other log, time or input.

Take either version of the old flags and either version of the whole side mark across a single legal visit. A mixture must never name a third valid ledger. If no valid ledger has this image the reader can hold it. An entire older image can still be accepted. The result does not identify the latest version. The formal definition checks both visits by pairing used-once with fresh or spent. Reversing the pair preserves the possible mixtures.

## Why the 196,608 values cannot overlap

A group consists of all ledgers with one particular old flag pattern.

1. Within a group the mark must distinguish every ledger.
2. Groups differing by one old flag must use completely disjoint mark sets. Take any record on the side where that flag is on. Flip it off and keep the mark unchanged. The resulting image must be safe both for the first visit and the second. If it names any ledger, that ledger would have to be *both* the neighboring fresh state and the neighboring spent state. Those are distinct. So the image must name none.
3. Conversely, disjointness across every neighboring pair of groups and distinctness inside each group suffice. Any cross-mix is then an unrecognized image. Both directions are proved.

For n parts the all-off group contains 2^n ledgers. Its neighbor with only the first flag on contains 2^(n−1). The sum is necessary for every n ≥ 1. The empty desk has one possible state and needs no bits.

## A layout that fits

Read parts in order, starting with the low bit. Skip the positions with an old flag on. For every remaining position store 0 for fresh and 1 for spent, packing these bits consecutively. The old flags tell the reader where the skipped positions were. Count the on flags.

| Number on | Side mark |
| --- | --- |
| Even | Packed value alone |
| Odd | Add 2^n to the packed value |

Every neighboring flag pattern changes the parity. Odd patterns always skip at least one position, so the upper group takes at most half as many values. The construction attains the sum exactly. Its maximum value for 17 parts is 196,607. It has no room for a reused mark on a neighboring group.

## The physical assumption changes the answer

Try the one-part reader with the compact layout. From one visit to two, the image changes from **1 | 10** to **0 | 01**. If the two side bits can separate, selecting the new high and old low with the new old flag produces **0 | 00**. This is the valid unused state. The app lets you choose the source of each wire and compare the earlier lamp layout.

The strong lower bound still applies if individual bits can separate. That larger fault model includes all whole-mark mixtures. In the other direction, a fixed spent bit per part plus the shared indicator in *One lamp* works even with separated bits. Together the two studies establish the same minimum binary width, although the compact example can fail. The two-kit deduction uses the shared stage encoding and the explicit identification of complete records. The exact minimum **number of distinct side values under individual-bit mixtures** is a separate question.

For a real buyer, establish which mixtures the storage system can expose. If that is unknown, testing only whole-field replacements can make an unsuitable layout look reliable.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

The test exposed 8,147 vulnerable compact edits among 10,206 seven-part increments when bits may separate. Which ones survived? These counts describe possible edits, not accident probabilities.
