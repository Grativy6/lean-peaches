# Pricing a change of question

[Human example](README.md) · [Receiver tests](sources.md) · [Clock theorem](clock.md) · [Checks](MAP.md)

## Same starting point

Use Work’s four pressure links, ten turn names and $m\ge2$ named contributors, each initially supplying a nonempty list. Independent copies are allowed. Live pressure links can be selected arbitrarily. At most one turn name can be ignored globally. The starting policy also allows at most one source to be ignored. Questions reset to the original evidence.

For **one pooled list**, 1,023 nonempty raw lists give 156 distinct original answer patterns. All clock changes give 883 return-path patterns, with the largest original group containing 37 of them. These cost 8 bits originally, 10 bits from scratch with the new clocks, or 6 extra bits when the original answer label is already known. The [merge check](../../EVIDENCE.md) includes every ordered pair of raw lists, including empty ones.

For the combined contributor rule only the views after skipping exactly one name need be saved. The overall answer is obtained by merging them. Each source survives in at least one such view. At the original clock each view is an interval list reduced by containment. Under clock changes each is reduced by [surviving return paths](clock.md).

## A count for any roster size

The following is the counting method in [rosters.rs](rosters.rs). Denote the reduction of a pooled turn set by $C$. It satisfies
$$
 C(A\cup B)=C(C(A)\cup C(B)).
$$
For any view let its largest compatible raw list be $M(A)=\bigcup_{C(B)=C(A)}B$. This union remains compatible by the identity. The program evaluates it over the 1,024 possible inputs and verifies the identity of the resulting label with the starting label. Adding a turn that is invisible on $A$ also leaves the answers unchanged on a superset of $A$, by the same union rule.

Fix all the views obtained after one departure. For each turn look at the names whose **absence** produces a view forbidding that turn, meaning it is missing from the largest compatible list.

- No such name means every source may supply the turn.
- One such name means only that person may supply it.
- At least two such names mean nobody may supply it.

Take all allowed assignments at once. Each surviving pool is within its own largest compatible list and contains the actual pool whenever a realization exists. The two endpoints have identical answers, so the intermediate pool does too, by monotonicity. This gives a unique largest assignment per realizable answer pattern. It need not equal the actual historical contributions.

Count the assignments fixed by that operation. Let $U$ be their union, $A$ the set assigned to everyone, and $E_i$ the disjoint nonempty sets assigned only to a single named source $i$. Temporarily name those sources in the order of their first exclusive interval. The rest of the roster has no exclusive intervals.

- A common turn needs no further check. Every one-departure pool actually contains it.
- For every exclusive turn in $E_i$, check it is forbidden by $M(U\setminus E_i)$. It is present after any other departure.
- For a turn outside $U$, either $M(U)$ forbids it, which suffices for every view, or at least two of the exclusive-source views must forbid it. Nonexclusive departures leave $U$ unchanged.

These tests use just the occupied exclusive groups and the common set, independent of the number of spare names. For $h$ occupied groups and $A\ne\varnothing$, assign distinct names in $(m)_h=m(m-1)\cdots(m-h+1)$ ways. For $A=\varnothing$, nonemptiness forces $h=m$.

The Rust enumeration checks 3,535,027 assignments with first-use naming. For clock changes the coefficients in increasing order $h=0,\ldots,8$ are

| Case | Coefficients |
|---|---|
| $p_h$, common set present | 883, 41,579, 321,565, 554,083, 314,099, 69,125, 6,035, 180, 1 |
| $q_h$, no common set | 1, 883, 26,259, 108,582, 120,598, 47,226, 7,114, 371, 3 |

The remaining coefficients vanish. For $m\ge2$, the exact number is
$$
 N(m)=\sum_{h=0}^{\min(m,8)}p_h(m)_h+q_m m!,
$$
where $q_m=0$ beyond the table. Using the original-clock reduction with the same code reproduces Work’s roster counts.

| Contributors on four links | Original answers | All clock changes | Fresh bits for clocks |
|---:|---:|---:|---:|
| 2 | 24,336 | 779,689 | 20 |
| 3 | 76,512 | 6,031,000 | 23 |
| 4 | 194,136 | 27,756,699 | 25 |
| 17 | 45,780,170 | 144,019,226,926 | 38 |
| 137 | 631,349,334,530 | 279,218,480,801,498,566 | 58 |

The last line has **137 people**, still just four pressure links. These are combinatorial fixed-label prices. The scripts do not implement an efficient ranker for every roster or claim an on-wire size.

## Independent checks and the upgrade price at three names

In [the Rust control](rosters.rs) each turn is absent, supplied by one of the three people or present after every single departure. All $5^{10}$ assignments are tested. An always-present turn may be supplied by everyone, satisfying nonemptiness. Sort and deduplicate the three-view tuples. In [the separate Python count](prices.py) process the ten intervals from short to long. For each view test whether the new interval can still affect reachability after a deletion. Where shorter paths already suffice, its presence is invisible. Group the eight possible supplier sets for that interval by the resulting visible answers. Their union gives the maximal possible support within that group. The triple count agrees in both calculations.

With arbitrary eligibility, every individual view can be requested alone. Those views are sufficient by merging. Thus the fresh counts are $156^m$ on the old clock and $883^m$ allowing retiming. For the conditional count weight each possible individual original list by how many clock summaries reduce to it. Multiply the three weights and group by the original combined three-source report.

| Change | Largest group inside one old report | Extra bits |
|---|---:|---:|
| Clock | 3,751 | 12 |
| Eligibility | 7,264 | 13 |
| Both | 26,255,749 | 25 |

All three maxima occur at the old report where every surviving pair shows precisely the four single-link turns. Every two sources together must cover all four. Another calculation groups individual lists by their missing singleton turns, requiring these missing sets to be pairwise disjoint. It independently checks the eligibility and joint maxima.

The largest group fixes what a sender retaining the evidence may need to add in the worst case. All other groups may reuse the same labels. A receiver who only has the old answers cannot generate missing information by computing longer.
