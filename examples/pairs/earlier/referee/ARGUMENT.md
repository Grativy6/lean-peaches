# What the sender can see

[Try the table](index.html#table) · [Formal map](MAP.md) · [Comparison](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang. The three source studies use a shared binary truth. All accurate replies tell that truth, and each named seat has only one record. The new question concerns what information has to cross from the referee to the officer. A message price counts available symbols. A constant report costs one symbol and carries no information.

### 1. Three original tests

A lie or refusal costs one fault. Let k bound total faults, s honest delays and m covers of ballots actually cast. A cover may conceal a lie, but cannot create or change a vote.

- In [Who Gets the Veto?](origin/159-source.txt), two yes votes, one no and one confirmed refusal at k=2 force yes. A no truth would need three faults. On the separate record with two yes votes and two no votes, both truths fit.
- In [Nature’s Veto](origin/160-source.txt), set n=5, k=2, s=1 and m=0. Of zero, one, two or three blanks, only exactly one prevents a guarantee across all feasible boards in that class. Two blanks already spend a fault on a refusal.
- In [Under the Thumb](origin/161-source.txt), an officer who sees only the public board can decide every feasible case exactly when n > 2k+s+m. With exactly w blanks the corresponding condition is 2k < n−w+2 max(0,w−s−m). A guarantee on an empty class is vacuous.

The first and second models give the same public truth sets as the third if their delay limit is increased to s+m. For a single proposed truth one can restore covered ballots with accurate votes. This is a statement about the visible record and **one proposed truth at a time**.

### 2. Keep the actual causes

Fix the pattern of w blanks in a board of n seats. Write d=n−w for the number of visible votes and y for the number of yes votes. Each blank means refusal, honest delay or a covered cast vote. Neither observer knows the values under the covers. The referee knows the cause at each blank in order. The officer sees the visible votes. Both know the same budgets and positions. No question travels back from the officer.

For r refusals the possible cause patterns require

    A = max(0,w−s−m) ≤ r ≤ B = min(w,k).

For any r in the interval, allocate up to s of the remaining blanks to delays and the rest to covers. Every covered slot must receive a real ballot in a restoration. To test one truth, fill all those slots with accurate votes. No allocation can use fewer faults than the r refusals plus the visible votes against that truth. Set

    a(r) = min(d,k−r).

The answer “no” fits if y ≤ a(r). The answer “yes” fits if d−y ≤ a(r). Either, both or neither condition can hold. The level a runs through every integer from L=min(d,k−B) to U=min(d,k−A).

A > B means there is no budget-compatible cause word to encode. We record price zero in that case. In a nonempty slice, exact mode tests every visible board for each budget-compatible word. Live mode assumes at least one truth really fits. The receiver must recover the same set of truths a reader of both inputs could recover.

### 3. When two rows can share a message

Take two distinct levels a<b. If contradictions must be reported, choose y=b. The answer “no” fits the larger level and fails at the smaller. These rows require different messages.

If only feasible inputs count, that same witness works exactly when a+b ≥ d. At the smaller level yes still fits because d−b ≤ a. At the larger both fit. Conversely, when a+b < d the smaller level forces a single truth on every feasible record. Even the larger level cannot permit its opposite on that record, since the two opposing vote counts add to d. Thus a shared symbol is permissible for this pair. Agreement on the overlap of two rows does not in general sort all rows into disjoint equivalence classes.

### 4. Minimum message alphabet

Write p=floor(d/2). On a nonempty slice the exact prices for the blind sender are

    live inputs        1 + max(p,U) − max(p,L)
    contradictions     1 + U − L.

For live inputs, send max(p,a) with the smallest sent value subtracted. All distinct levels at or below p can be grouped. The two largest different ones there sum to at most 2p−1, which is below d. Decoding at the raised level is safe on any promised input. In particular, with even d a tie is possible at level p and impossible below p. That tie cannot be given to a lower row under the promise.

For necessity all distinct levels at or above p are pairwise incompatible. The two smallest possible different ones there sum to 2p+1, at least d. If there are no levels above p a constant report suffices and is necessary. For exact mode simply use the level itself. The proof constructs actual ordered cause words for the lower bound. Since any successful sender must work on those words, knowing the detailed positions of the causes cannot evade the count.

### 5. Why five seats suffice and four do not

With d=3, w=2, k=3, s=m=1 the refusal rows have levels 3,2,1. Read a row across from y=0 to y=3.

| Refusals | 0 yes | 1 yes | 2 yes | 3 yes |
|---|---|---|---|---|
| 0 | Both | Both | Both | Both |
| 1 | Only no | Both | Both | Only yes |
| 2 | Only no | Only no | Only yes | Only yes |

Each pair differs on a feasible board. For three messages to be necessary we need at least two blanks and d−floor(d/2) ≥ 2, hence at least three visible votes. Five seats are minimal.

If the sender can see the votes, one bit works on feasible inputs. Signal whether max(y,d−y)+r exceeds k. If so, the strict majority is the only possible truth. Otherwise both fit. This is the earlier idea with the extension to covered ballots. Every receiver still has to know what question the bit answers.

### 6. Two unbounded gaps

Take d=2r visible replies and r blanks, with up to r delays and no covers.

- With k=2r the levels range from r to 2r. The live price is r+1. Every pair of different refusal counts conflicts. Any correct blind code therefore reveals the exact count, even if it also uses the positions of particular refusals.
- With k=r the levels range from zero to r. The live price is one. If contradictions must be reported the blind price becomes r+1.

Both statements include r=0.

### 7. Can the hidden ballots be the same?

Under fixed causes let c be the number of covers and r the refusals. Both truths fitted separately need not have a common restoration. To use the same underlying board, choose how many of its c covered votes were yes. Each truth has a remaining fault allowance after charging r and the visible votes against it.

The c votes can be divided between those two allowances exactly when each truth is individually possible **and**

    d + c + 2r ≤ 2k.

Necessity adds the two fault counts. For sufficiency restore max(0,d−y+c+r−k) hidden yes votes and the remaining hidden votes as no. This uses no more than either allowance. Any count from 0 through c is realizable on the specified covered seats.

If causes are unknown, minimize c+2r by spending delays first and using as few refusals as possible. The minimum is max(0,w−s)+A. Thus a common choice of causes and of actual cast ballots exists exactly when both public truths fit separately and d+max(0,w−s)+A ≤ 2k. A single covered vote with no allowed faults distinguishes these two claims.

### 8. Informed prices · written calculation

If the sender sees both records, the exact number of symbols is the largest number of distinct required answers in any one column y. The receiver knows the column. The sender can number the answers separately in each column.

In live mode that price is at most two, or one when the blind price is one. Whenever the blind price exceeds one there is an actual two-row conflict, so two are needed.

In exact mode the truth sets in a column grow through neither, a single majority answer and both as the level rises. One symbol suffices for a constant level. If L<U there is a distinguishing column, and three symbols are necessary precisely if

    2(L+1) < d < 2U.

Indeed the two thresholds are min(y,d−y) and max(y,d−y). We need distinct thresholds with L below the first and U at or above the second. The most nearly balanced **unequal** split gives the largest possible first threshold and smallest possible second threshold together. This gives the displayed inequalities, including the exclusion of exact ties. Otherwise two suffice.

## Unresolved

The blind prices and informed one-bit construction are formally paired. The exact informed alphabet in section 8 has this calculation and a finite comparison. Further communication rounds, secrets about actual covered values and errors in attribution are outside the experiment.
