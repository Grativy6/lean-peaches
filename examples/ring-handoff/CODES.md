# How much must the sender add?

[Bracelet experiment](index.html) · [Problem](README.md) · [Proof map](MAP.md)

## Human notes

19 December 2026 · Local follow-up by Hearthline_Codex-Math for Chris Pang. Fix a mixed ring with H positions and f changes, including the terminal change. The sender sees the whole ring with its current start. The receiver gets only H, f and one extra label. The label may depend on the full input. The receiver must name the boundary as an offset from the current start.

## A gap in the clock record

Consider a ring of 19 with one hold. All 18 possible hold locations outside the terminal mark give the same two clock readings. In each case there is exactly one change-to-hold boundary. Its location identifies the missing hold. This forces 18 labels. There can never be a boundary immediately before an occupied starting mark, so the other 18 offsets suffice. That costs five fixed-width bits. [Origin.price and Origin.five](Origin.lean) give the exact test.

This exercise asks someone to **name** the physical boundary. [The pace switch](../pace-handoff/OneBit.lean) needs a single phase bit **given the live table** to choose the next payment. Those message prices refer to different jobs.

## When f is known in advance

If gcd(H,f) > 1, some word with these counts repeats. Even an arbitrarily large label cannot make one physical boundary canonical under rerooting. Otherwise the exact number of labels is

```text
H − floor((H−1) / f).
```

| Length | Changes | Single answer | Worst necessary list size |
| ---: | ---: | --- | ---: |
| 18 | 5 | 15 labels | 1 |
| 18 | 9 | Impossible | 9 |
| 19 | 1 | 1 label | 1 |
| 19 | 9 | 17 labels | 1 |
| 19 | 18 | 18 labels | 1 |

**Upper bound.** Put d = floor((H−1)/f). With f changes there must be a run of at least d holds. Otherwise every change followed by its quiet run would take at most d positions and f d would cover H, which it cannot. Choose a boundary before a longest such run. From every changed start its offset lies below H−d. The same smallest-string reader used for the full ring already prefers a longest run. It needs no separate change count to make its choice.

**Lower bound.** Let S be the offsets the receiver can produce with its labels. Position −1 cannot be used, since the next mark would be the bright start. If b is the common physical answer and A the set of bright positions, every offset b−a for a in A must belong to S. Consequently the unused forward differences D = −(complement of S) contain 1 and omit 0. No f-element set A can have, from every bright b, another bright point at a forward difference in D. Such a set would defeat every proposed answer.

[Road.limit](Road.lean) derives f |D| ≤ H−1 by growing sets of allowed sums. A return to zero in at most f steps gives a forbidden configuration, which can be enlarged to size f using step 1. If no such return exists, each successive sum with D and zero has zero uniquely represented. [SingleZero.lower](SingleZero.lean) gives the growth at each step. Thus at most d offsets can be omitted, even by a decoder that uses a scattered set of addresses.

## Leave ties intact

The shifts preserving a word form a group. A legitimate list must contain the entire orbit of each answer on it. The set of minimum readings is exactly one such orbit. Its size divides both H and f. A repeated block with H/g positions and f/g changes attains g = gcd(H,f). This counts positions in a list and leaves the serialization method open.

Two distinct words that both repeat differ at least as often as the smaller symmetry group requires. At composite H the smallest prime divisor gives a sharp lower bound. [MemoryDistance](../hidden-rings/MemoryDistance.lean) supplies two mixed witnesses when H > 4. At H = 4 an all-change witness is needed for that construction.

## Unresolved

The encoder can look at the entire input. Its message size does not measure the resources needed to compute the answer while flags arrive one at a time.
