# How soon can the first reader stop?

[Example](README.md) · [Interactive reader](index.html) · [Proof map](MAP.md)

## The contract

There are n groups with positive integer sizes cᵢ. For example, a group may contain all the count ledgers with the same number of double flags. Sender and reader agree on group numbering, the order of ledgers within each group and a binary codebook. Unused bit patterns are allowed.

A full message has B bits. Each group gets one prefix shared by all its members. Distinct groups must have disjoint sets of completions, so one valid prefix cannot be an initial segment of another. Group i must be known after at most hᵢ bits. Withholding the suffix is separate from deciding when to stop.

Use wᵢ for the fewest bits needed to name a ledger inside group i. That is the smallest nonnegative w such that cᵢ ≤ 2ʷ. A singleton needs zero.

**The message exists precisely when**

    ∑ᵢ 2^max(wᵢ, B − hᵢ) ≤ 2^B.

Negative differences can be replaced by zero. The rule works for a common deadline as well as a different deadline per group. Groups with no members are omitted. The empty family is vacuous in the formal model.

## Why even unused slots count

A prefix of length d reserves all 2^(B−d) messages beginning with those bits. If u = B−d bits remain, the prefix represents an integer p written in d digits, including leading zeros. Its completions form the half-open integer interval

    [p × 2^u, (p+1) × 2^u).

The requirement d ≤ hᵢ forces u ≥ B−hᵢ. Naming all cᵢ ledgers forces u ≥ wᵢ, even if the sender chooses some other fixed-width suffix numbering. So the smallest permitted block has size 2^max(wᵢ,B−hᵢ).

The blocks must be disjoint. If two overlap, at least one full bit string begins with both prefixes. This contradicts an unambiguous first stop. Conversely an unambiguous stop on every possible completion prevents overlap. The indispensable cost is the sum of the block sizes, even when only some of their suffixes are used. One cannot give a gap within a stopped group to another group without changing that stop.

## Why the price is enough

Take each group’s smallest permitted block. Visit the groups in decreasing order of block size, breaking ties by original position. Place each block immediately after the last. Every earlier size is a multiple of the current size. Consequently the new block begins at a multiple of its own size and is exactly the set of completions of one prefix. The inequality puts all of them inside the B-bit space.

The formal construction computes each prefix value by summing the larger block sizes and earlier equal sizes in units of the current block. The Rust program sorts and uses a running offset. Either way, the full integer for page x in group i is

    v = pᵢ × 2^uᵢ + x,     0 ≤ x < cᵢ.

Dividing v by 2^uᵢ gives pᵢ and the remainder gives x. The declared prefix test selects exactly one group. All pages in that group have the same initial string, and the complete messages distinguish every group-page pair. An assigned prefix followed by x ≥ cᵢ is a rejected page. The empty prefix is possible if the group is known with no input.

## What one more bit buys

When the deadlines do not bind, each group reserves its size rounded up to the next power of two, leaving a size already equal to a power of two unchanged. Each rounded block is at least cᵢ and at most 2cᵢ. Therefore if the flat catalog fits in B bits then a prefix-first catalog fits in B+1 bits with no binding deadlines. The three groups 1, 4, 3 show why that last bit can be necessary. Eight ledgers fit in three bits, but the rounded blocks require nine slots.

A tighter deadline can cost more or make the request impossible. For example with sizes 4, 2, 2 and deadlines 1, 2, 2 the price at B=3 is 4+2+2. Moving the first deadline to the second group gives 4+4+2. At B=4 the second request fits exactly with 4+8+4.

## A finite stopping rule

Let T be the largest value of hᵢ + wᵢ, or zero for an empty family.

- Increasing the full width by one can at most double each block. Capacity doubles, so a working width keeps working.
- At any width at least T, the deadline term B−hᵢ is at least wᵢ in every group. From there each additional bit doubles every block exactly. A failure there persists forever.

Thus testing width T decides whether **any** width works. A passing width with a failing predecessor is minimal. Width zero has no predecessor. At T the price divided by capacity is the sum of 2^(−hᵢ). This explains why eventual feasibility depends only on deadlines once every group is nonempty. It is also the familiar binary prefix-length budget. The paired proof uses integer arithmetic throughout.

## Where to stop on the 23 cases

A single flat number addresses 35 ledgers. Both readers know which catalog it is and how to interpret the original counts. A six-bit code with deadlines of three reserves 8, 8, 16, 16 and 8 messages for the five totals. It uses 56 of 64 slots. Of the reserved slots, 35 name actual ledgers and 21 have no page. Eight lie outside every assigned block.

For six double flags, prefix `00` selects the third group. Page nine appends `1001`. Its complete integer happens to be nine as well. Keeping only the integer would lose both leading zeroes unless the width travels or is already known. The reader must also know which format was used. The original flat page was 29.

A first answer that arrives by a deadline may arrive earlier. The guarantee applies at the declared stop. A system that automatically records the entire first three bits poses a different question.
