# Why the counts suffice

[Try the envelopes](index.html) · [Scope and examples](README.md) · [Proof inventory](MAP.md)

The manual is a multiset of lengths. Multiplicity matters. The physical order of the chains and drawer labels is excluded.

## From lamps to counts · hand proof

Mark an empty drawer by one. The lamp rule on a chain forbids consecutive zeroes. For a path of length n there are at most ⌈n/2⌉ zeroes, so the minimum number of ones is ⌊n/2⌋. Alternating marks attain the bound. With N drawers and c odd chains, the minimum card size is m = (N − c)/2. The allowance k = (N − 1)/2 leaves (c − 1)/2 slots. For c ≥ 3 the entire m + 1 layer is included.

Write a = d + 1 for the **factor** of an even length 2d or odd length 2d + 1. Each a is at least two. Write M for the number of smallest cards.

### Even chains and envelope A

Choose the d nonadjacent zeroes of a cheapest word of length 2d. Subtract 0, 1, …, d−1 from their increasing positions. This gives d positions among d+1. Conversely, adding those offsets restores the separation. One omitted position specifies the choice. Hence there are a choices.

In the original row the j-th zero lies at either 2j−1 or 2j. Its position switches according to whether the omitted position is at or before j. The two positions are marked on j and a−j local choices in some order. An odd path has a unique cheapest word. The choices on separate paths combine independently. Consequently M is the product of all the even factors, or one for an empty product.

An even path contributes the following pairs to A, for j from 1 to a−1.

    j × (M/a)      M − j × (M/a)

Equivalently, send two copies of each positive multiple of M/a below M. Each of these frequencies is strictly between zero and M. An odd chain contributes none to A.

### Odd chains and envelope B

On a path of length 2d+1 the unique cheapest pattern marks exactly the even positions. Position 2i+1 never occurs. Insist that it now occur. The two unconnected remaining stretches have lengths 2i and 2(d−i). The chosen position plus their cheapest covers costs d+1, using the whole extra blank. The rest of the office can only make cheapest choices. Conversely these choices all yield legal cards.

There are (i+1)(d−i+1) local choices. With j = i+1, the contribution to B for j from 1 to a is

    M × j × (a+1−j).

A sender who only sampled the stack need not see either pattern.

## From counts to the unique manual · Lean and Rocq

Start with the formulas above. They are named AtIndex, Strip and Sheet in the [shared vocabulary and statements](common/BlindTables.terms).

1. **Recover M.** Each x in A has a partner M−x. The partner of the minimum must be the maximum, since a larger entry would have a smaller partner. If A is empty no even chain contributed, hence M=1.
2. **Read a factor.** Each remaining even block has minimum M/a. For odd blocks, j(a+1−j) − a = (j−1)(a−j) ≥ 0, with equality at both ends. Their minimum is Ma. A global minimum x belongs to a block and must be that block’s minimum. Recover the factor M/x in A or x/M in B. Keep the original M for every step.
3. **Remove a full block.** Removing the required multiset leaves exactly the union of the other blocks. When several entries agree, removing different copies cannot change the remaining multiplicities. Each successful step consumes at least one entry. An even block has 2(a−1) entries and an odd block a, so the remaining size bounds the next factor. The formal reader limits the number of steps by the initial size of each sheet.
4. **Test the whole answer.** Require factors at least two and at least three odd chains, with an odd number of them. The parity applies to the number of those chains, regardless of their factors. Rebuild A and B from the recovered lists and their product M′. Compare both as multisets, preserving every copy. The formal test recomputes the scale from the answer. The direct comparison M′=M is also necessary by QuotaLaw.

Arbitrary bad inputs may make a partial peel misleading. In the formal implementation, out-of-range guesses stop the loop and erasing an absent value changes nothing. The final comparison still has to explain the **entire original input**. For any valid explanation the induction above recovers it up to permutation, which proves completeness. Success itself exhibits a valid explanation, which proves soundness. Any two explanations are permutations of the same returned lists.

As a separate check, A consisting of just x and x forces M=2x and one even factor two. This predicts M′=2. For every integer x>1 that contradicts the predicted count, regardless of B. DoubleLaw proves this family of refusals.

## Back to the clerk

The Rust implementation removes two copies of each positive multiple, with a counter for each value. The proofs generate complementary pairs and delete one element at a time. The [executable tests](results/Execution.txt) use a third calculation from the adjacent-drawer constraint. Different implementations still share the same interpretation of the question.

The answer identifies a manual. It cannot select a physical member of a set of indistinguishable slips.
