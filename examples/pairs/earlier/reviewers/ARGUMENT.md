# How to repair a circular review

[Try it](index.html) · [Formal map](MAP.md) · [Inspect the rows](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang. This comparison uses the [earlier occurrence test](origin/Review.txt) and the [binary obstruction](origin/Triangle.txt). The new repair calculation retains the original choices at every link.

### 1. What has to be true?

A draw assigns one bit to each of n named seats in clockwise order. Link i permits ordered pairs from i to i+1, with the final link returning to seat zero. A complete draw respects every table.

There are three different questions.

1. Can neighboring observers agree on the occurrence they share?
2. Does any complete draw work?
3. Does **each** pair in each table occur in at least one complete draw?

For the first, #164 checks a middle occurrence by both draw number and name. Its packed value for occurrence (e,x) is (e+x)²+x. The earlier offer theorem checks the proposed translation against the actual packed evidence. Applying it at each successive link forces the draw numbers to agree throughout the circle and each ending value to be the next starting value. Conversely any complete draw supplies such linked observations. This establishes the connection to an assignment of one bit per seat. The observations are assumed truthful.

For the second and third, local agreement means the incoming and outgoing tables at every seat have the same possible values there. The public three-reviewer test also rules out empty tables. The original #165 result classifies **all** binary triangles passing that local test but having no complete draw. Each table must be exactly same or different and the number requiring a change must be odd. Every such triangle fails. The new argument below applies to these cases and to longer rings whose initial tables are all same or different.

### 2. Keep the two original pairs on each link

Write gᵢ=0 for same and gᵢ=1 for different. The original pairs satisfy y=x ⊕ gᵢ, where ⊕ means addition modulo two. At either input x we can pay one to allow the other output too. A menu lists which extra pairs are available. We may use a subset. The two original pairs at every link always remain.

Unroll the circle at A. Let pᵢ be the parity of the changes before link i. Toggle each value by its prefix parity, including the returning value at position n. This operation is its own inverse. Each original pair now keeps the current bit unchanged. Each extra pair flips it. Label that permission by its input in these coordinates, u=x ⊕ pᵢ.

If the starting number of changes was odd, the new value at the end must be opposite the one at the start. If even, it must be equal. The transformation preserves the physical pair being witnessed and the number of additions.

### 3. The odd case · a witness for a single pair

Adding any one permission at link j with label u gives a complete draw. Start at u, flip there, and keep the other value to the end. With only that extra permission no other draw is possible. Both original pairs at j remain unsupported.

Every extra pair, even in a larger menu, has this one-flip witness. It remains to check each original pair, now x → x at a link i. At least one of the following two witnesses must be available.

- A later permission with label x lets us stay at x through i and flip afterward.
- An earlier permission with label 1−x lets us flip to x before i.

For necessity take any witnessing draw. If its initial value was x, it must leave x somewhere after i to end at the opposite value. Otherwise it left the opposite value before i to reach x. Either way one of the two permissions exists.

### 4. Two patterns are sufficient and exhaustive

Look at the available extras in transformed coordinates.

**Three distinct links with alternating inputs.** Choose a<b<c whose extra labels are u, 1−u, u. For an original input u use the last change when i<c and the middle change otherwise. For the other input use the middle when i<b and the first otherwise. Each extra has its own witness too.

**Two distinct links each with both inputs.** For either original input choose a change on a double link different from the link being tested. Pick the input needed on that side. This uses four additions.

**Why nothing else is needed.** Suppose every advertised pair has a witness. There must be some extra when n is positive. Take the earliest changed link a.

- If both inputs were added there, the two original pairs at a require both types of inputs later. If those later inputs occur at the same link, we have two double links. Otherwise choose the extra at a that alternates with those two later inputs.
- If a received just u, its original other input requires a later extra labeled 1−u. Take the first such link b. Its original input u needs either an earlier extra 1−u or a later extra u. The first is impossible by choice of a and b. The later one completes the triple.

Thus every complete repair contains a successful three- or four-addition repair. Check the triples first. With unrestricted additions and at least three seats the price is three. With only two double links available and no alternating triple it is four. Without either pattern no allowed repair exists. Here the word “repair” means full pair support. A single successful draw has the smaller price one.

For example, for same, same, different, the additions AB 01, BC 10, CA 00 have transformed inputs 0,1,0. The four draws 000,010,011,110 jointly realize every allowed pair. Every triple of changed positions has two alternating input choices under the unrestricted menu. This counts 2 times the number of three-element sets of links. The price and the characterizing patterns are paired. The enumeration of distinct smallest menus uses this counting argument.

### 5. The even case

An unchanged system with an even number of differences has the two constant walks in transformed coordinates. The least repair costs zero for any menu. If an editor **publishes additional pairs anyway**, an extra at i with input u must have a partner at a different link j with input 1−u. Indeed the walk has to get back to its starting value. Conversely use the two changes, keeping the bit unchanged elsewhere. Even a table allowing both directions on one link cannot supply its own second change in one draw.

### 6. How to challenge a green check

Put A=B=C at the beginning and add just AB 01. The old draws 000 and 111 still work. No actual draw uses the new pair. Conversely, on the odd starting triangle, AB 01 makes 011 possible but leaves four of the old pairs unused. The [reader](index.html#desk) reports these losses even when the count of complete records is positive.

Now change only a draw number in [the second test](index.html#draws). Both local steps still pass. A translation that repeats the proposed B cannot change which draw the supplied middle record describes.

## Unresolved

The all-length price theorem starts with copy or flip on each binary link. Arbitrary starting tables are covered by the original triangle obstruction only for three seats and under the local agreement hypothesis. Different edit costs, deletions or constraints on entire assignments would change the question.
