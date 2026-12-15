# Buying the two-departure answers from scratch

[Human example](README.md) · [Update price](upgrade.md) · [Exact recurrence](price.py) · [Direct controls](direct.py)

## Results

Take a known roster of $m$ people. Initially all $n$ pressure links are usable and at least one turn is supplied. A query can disable any links and withdraw all turns from up to two named people. The receiver must determine whether a turn still has a contributor and every link it needs. The [chain result](../withdrawals/labels.md) gives the physical interpretation for the specified pressure and turn bounds.

| People | Policy for one turn | Four-link answer patterns | Four-link bits | 137-link bits |
|---:|---|---:|---:|---:|
| 3 | One supplier | 17,643 | 15 | 785 |
| 3 | Independent copies | 74,087 | 17 | 794 |
| 4 | One supplier | 53,588 | 16 | 803 |
| 4 | Independent copies | 261,671 | 18 | 820 |

These are minimum fixed widths from the number of distinct answer patterns, with a shared codebook and no previous record beyond the starting conditions. The large values use exact integer arithmetic. The [update encoder](refresh.py) handles the separate problem where previous answers are available.

## The row state

Use the [summary criterion](upgrade.md) at allowance 2. Each interval cell contains no names, one name, an unordered pair of names or a star for at least three names. For $m\ge3$, the row of all intervals ending at $j$, in order of increasing left endpoint, has three cutoffs
$$
 0\le B\le C\le A\le j .
$$
The first $B$ cells are stars. The next $C-B$ have the same pair. The next $A-C$ have the same single name. The rest are empty. If both a pair and a single occur, the pair contains the single. This follows from nesting of the underlying support sets.

Let $(b,c,a)$ be the previous cutoffs. The three cutoffs cannot decrease. Each new entry must include the old entry above it and the new one to its right, up to saturation. For independent copies this suffices. Build from shortest intervals upwards. Add any missing names on the interval itself and use the whole roster if necessary to create a star.

### When a pair appears, $B<C$

The new pair has the following number of choices.

| Previous row | Choices | Reason |
|---|---:|---|
| $B<c$ | 1 | Old pair still overlaps |
| $c\le B<a$ | $m-1$ | Old singleton must be included |
| $a\le B$ | ${m\choose2}$ | Neither name constrained |

For an additional single-name block $A>C$, its name is forced if $C<a$. Otherwise there are two choices from the new pair.

With only one supplier per turn, exclude $A=C>a$. The shortest pair would have no occupied proper subinterval. Every other pair can be made by adding at most one missing name to its children. A star bordering a pair can always add a third name if needed.

### When there is no pair, $B=C$

For independent copies a single-name block, if present, has $m$ choices if $B\ge a$ and one otherwise. No single-name block means one choice.

For one supplier per turn, the shortest star needs two distinct supporters already below it. If $c=B$, that old column supplies them whenever the star exists. If $c<B$, the only remaining possibility is $a=B<A$. At the star’s position the previous row then supplies a single name, and the new entry to its right can choose any of the other $m-1$ names. If $B<a$, the previous name would be forced on the right as well. If $B>a$, the old position would be empty. These checks cover every transition because all other cells of a constant block inherit its value from the right.

## Prefix sums for long chains

Let $F(B,C,A)$ count histories up to the previous row whose respective cutoffs are at most $B,C,A$. Include the empty history. At length zero its count is one, and bounds beyond the previous length are clamped. Use zero for negative bounds. Put
$$
 D(B)=F(B,B,B),\qquad
 W(B,C,A)=F(B,C,A)+(m-2)F(B,B,A)+{m-1\choose2}D(B).
$$
The two increments in $W$ increase the pair multiplicity from one to $m-1$, then to ${m\choose2}$.

For $B<C$ the count **at** the new cutoffs is $W(B,C,A)$, plus $W(B,C,C)$ when $A>C$. When $A=C$ and each turn has only one supplier, subtract $W(B,C-1,C-1)$ instead.

For $B=C$ with independent copies the count is
$$
 F(B,B,A)+\mathbf 1_{A>B}(m-1)D(B).
$$
For $B=C$ with a single supplier it is
$$
 F(B,B,A)-F(B-1,B-1,A)
 +\mathbf 1_{A>B}(m-1)\big[D(B)-D(B-1)\big].
$$
The first difference selects the previous $c=B$, and the second selects $a=B$. Together they implement the choices above.

Sum over the three cutoff coordinates to obtain the next prefix table. [price.py](price.py) computes new counts in descending order before accumulating them. There are $O(n^4)$ integer operations and $O(n^3)$ working entries. At the end remove the single empty pattern and take the ceiling of the binary logarithm. The bit lengths in the output use integer comparisons.

## Independent controls

For each person only their inclusion-minimal intervals matter. They determine every live-mask answer for that individual. With independent copies, arbitrary choices of the individual lists are possible. With one supplier per turn, their minimal lists must be disjoint, since every such interval must occur in its own original log. Conversely disjoint lists themselves realize the pattern.

[direct.py](direct.py) enumerates raw single-person logs and groups them by their answers on every mask. It then takes products of the resulting lists and directly pools the masks of whoever remains. With at least three names, testing exactly two withdrawals also determines all smaller withdrawals by OR over their two-name extensions. Every retained witness can be kept in some such extension.

At four links, each person has 42 different lists including empty. With four people the direct check examines $42^4=3,111,696$ tuples including empty. It recovers each of the four-link counts above, without the row recurrence. With three people and independent copies the exact control is $\mathrm{Catalan}_{n+1}^3-1$ for every $n$, since withdrawing the other two isolates each individual. The script checks this through 137.

## Unresolved

For four people and one supplier per turn, an existing one-departure summary can require up to 51 distinct updates on four links if no names are known. The direct enumeration also gives 51 after one known departure and 14 after two. What is the corresponding sharp update price on longer chains?
