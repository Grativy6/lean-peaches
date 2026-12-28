# When the first mistake is compulsory

[Inspector](index.html) · [Replay](MAP.md) · [Lean](lean/BeforeTheTrip.lean) · [Rocq](rocq/BeforeTheTrip.v)

## Words, typos and decisions

An order is a fixed-length binary word. Its name is a distinct nonnegative integer. The distance between two words of equal length is the number of positions where their answers differ. Changing k different answers gives a unique word at distance k. There are C(n,k) such words for an n-bit source. A reader returns zero for hold and the identifier plus one for a filing. Any positive result other than the right one counts as a mistake.

A reader **keeps one** if it returns the right identifier on every clean order and on every single change. The objective is to minimize wrong filings, with no penalty for holding at greater distances. At minimum separation at least three, no received word lies within one change of two different orders. The nearest reader files the sole order within one change and otherwise holds.

## Exact count for any finite catalogue

Suppose distinct orders are at least d apart with d ≥ 3. Fix x. Write t for the number of other orders exactly d away.

If the reader can explain a received z as a single change from y different from x, then the distance from x to z must be at least d−1. Between two and d−2 changes the nearest reader always holds.

Now change exactly d−1 positions of x. If z looks like a clean order or a single change from another order y, the triangle inequality gives

    d ≤ distance(x,y) ≤ distance(x,z) + distance(z,y) ≤ d.

Every inequality is tight. The order y is a distance-d neighbor, and z matches y everywhere except one of the d positions on which x and y differ. Conversely, each choice of neighbor and remaining position gives one such z. The d choices for a single neighbor are distinct. Two neighbors cannot share such a z, because they would then be at most two changes apart.

There are **d × t** compulsory mistakes for x on this layer. The nearest reader makes exactly that many. This also classifies each individual z. A word on that layer forces a mistake for every reader keeping one exactly when it is one flip from some legal order. When t is zero the count is zero and the first actual error may occur later for this source.

The formal proof enumerates the words one flip from every legal order and keeps those at the selected distance from x. It proves the resulting list has no duplicates. It also enumerates all words at the selected distance by branching on whether the first bit changes. The two enumerations give a lower bound for any reader and a matching upper bound for the nearest reader.

## Why timing matters

The old seven-column invoice comes from the [pinned five-face theorem](lean/pinned/FiveFaces.lean). Its eight orders form four opposite pairs. Among the seven answers, any two questions collectively exhibit all four patterns. Normalize column labels using one row from each pair. Exactly one of eight possible normalized columns is missing.

Add that column. Apart from opposites, every pair is at distance four. Opposites are at distance eight. Every source has six distance-four neighbors. Removing one position makes three of those neighbors distance three. Exactly one order in each other opposite pair disagrees at that position. The first compulsory counts are therefore

| Width | First forced layer | Neighbors | Forced | All patterns on layer |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 2 | 3 | 3 × 3 = 9 | C(7,2) = 21 |
| 8 | 3 | 6 | 4 × 6 = 24 | C(8,3) = 56 |

**Can some different bit do as well?** Any bit assignment is allowed, even one that gives equal bits to opposite orders. With the original answers at distance at least three, fixing one error and holding every double is possible exactly when the new minimum distance reaches four. Otherwise two changes on one row can mimic a single change on another.

So every pair previously at distance three must get different bits. On each such pair a successful assignment agrees with the missing column on both ends or disagrees on both. These edges connect all eight rows. The proof checks a path of at most three steps from row zero to each row for each possible missing key. It then propagates the label agreement. The added bit is forced everywhere up to a global reversal. Opposite orders end up getting opposite bits as a consequence. On this invoice the two strings, in A to H order, are 00010111 and 11101000.

The proof places K at the front of each word for ease of induction. The wire places K last. The individual proofs explicitly move K to the front of a checked eight-bit input. The two seven-bit origins A and D in the [worked collision](README.md#try-the-three-stories) reach the same delivered word. Any local transformation followed by a reader still has to make the same decision on identical input. This remains true even if the clerk generates a longer record.

## The deletion average

Take any finite equal-width catalogue with separation at least d, with 4 ≤ d ≤ n. Removing position q preserves separation at least d−1. For a given source let t(q) count the distance-(d−1) neighbors after deletion. They are exactly the old distance-d neighbors differing at q. Summing t(q) over all positions counts each such neighbor d times. Thus

    sum of forced counts after deletion = (d−1) d t.
    sum of layer sizes after deletion   = n C(n−1,d−2) = (d−1) C(n,d−1).

The average fraction across deletions equals the original fraction. The proof uses cross multiplication and an induction for the marked subset identity. No division convention is needed. The seven-answer invoice attains that average at **every** deletion from the completed eight. This stronger property uses its opposite pairs.

For a control, take 00000 and 11110. Their distance is four. Four of ten three-change patterns are compulsory mistakes for each source. Delete any of the first four positions and the two-change count is three of six. Delete the last position and it is zero of six. The average is 12/30, equal to 4/10.

## What the proof leaves with a person

A hold is an instruction to seek evidence. It does not claim which original was sent. Even 01101100 can result from D if both line 2 and the check were damaged. Anyone promising a particular error model, a complete catalogue or a check captured before transport has to support that premise separately.
