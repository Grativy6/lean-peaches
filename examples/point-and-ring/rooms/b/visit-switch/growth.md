# What one change can reveal on long lines

[Visit rules](rule.md) · [Four-link prices](four.md) · [Construction and reader](one_change.py)

All widths here are fixed-width worst-case answer labels with a shared decoder, known roster and known policy. They exclude source records, authentication, the decoder and the query itself. Write $m\ge2$ for the number of people, $k\ge0$ for the turn withdrawal allowance and $n$ for the number of pressure links.

## One change and a corrected clock

Even with all constant-exclusion answers on every clock, which already include all scheduled answers on the original clock, **one change** can require a new message of at least
$$
 \left\lceil\left\lfloor\frac{(n+1-m(k+1))^2}{4}\right\rfloor\log_2(m+2)\right\rceil
 \quad\text{bits}
$$
when $k\ge1,\ n+1\ge m(k+1)+2$. This is a lower bound. The raw $m+2$ response symbols for every interval give an upper bound of $\lceil\binom{n+1}2\log_2(m+2)\rceil$. For fixed $m,k$ the extra cost is therefore quadratic in $n$.

**Construction.** Reserve $m(k+1)$ consecutive middle ticks as hubs. Split the remaining ticks as evenly as possible between a left block and a right block. Every turn crossing directly from left to right independently has one of $m+2$ states, absent, one of $m$ sole suppliers or permanent. Use no other edges except the following two systems of backup routes. Each connects every left tick to every right tick.

1. Use $k+1$ single hubs with both legs supplied only by person 1, Alice.
2. Use $k+1$ separate rows of $m-1$ hubs each. The first leg into each row belongs to person 2. The subsequent legs, ending at a right tick, belong successively to people $2,3,\ldots,m$. For two people this is just two legs by person 2.

Place the first hubs of **both** systems early, all later stages and the right block late. Within each system connect the first hubs to each other in increasing order by permanent turns. This gives $2\binom{k+1}2\ge k+1$ protected subturns inside every crossing. It also makes every source list nonempty. No connection skips a later stage or switches systems.

**Why the old reports agree.** If Alice is excluded globally, the second system survives. Otherwise the first survives. Each gives $k+1$ paths sharing no turn names, so the direct crossings never matter to global answers. On the original clock even unrestricted visit choices leave enough protected subturns for a yes whenever a crossing fits.

**Why one change reads every symbol.** For final exclusion Alice, exclude person 2 early, then Alice late. The second system has no entrance and the first no exit. For any other final exclusion, exclude Alice early, then the desired person late. The first system loses its entrance and every row of the second loses a required stage. No crossing can be chained to another because there are no turns within the left or right blocks. Use the shifted pressure jump for the desired pair with no ignored turn. The answer reads the direct crossing at that final exclusion. Trying each name distinguishes all $m+2$ states independently.

At $n=137,m=3,k=1$ there are 66 left ticks, six hubs and 66 right ticks. The old reports therefore leave at least $5^{4356}$ choices. Distinguishing them takes **10,115 extra bits**. [The replay](../../EVIDENCE.md) checks every position and symbol on 12 smaller configurations and nine positions on an actual 137-link input. The proof above accounts for the entire family.

## The original clock alone

For fixed $m,k$, the minimum width **from scratch**, uniformly for any positive change allowance, is
$$
 (k+1)n\log_2 n+O_{m,k}(n).
$$
With zero changes it is $\Theta_{m,k}(n)$.

**Lower bound.** Give everyone link 1 alone. At visit $j=k+2,\ldots,n$ let Alice supply $k+1$ turns with distinct starting links chosen from $2,\ldots,j$. This yields
$$
 L=\prod_{j=k+2}^n\binom{j-1}{k+1}
$$
different reports. To distinguish any two, pick a visit where they differ and the shortest turn in the symmetric difference at that visit. Exclude Alice before it and someone else from that visit on. Activate just the differing turn’s links. Earlier turns from Alice are ineligible and later turns cannot fit. Every shorter turn at the same visit is common, so there are at most $k$ to ignore. The chosen turn decides the answer.

**Upper bound.** At each visit order the submitted turns shortest first. Keep a first group up to but excluding the first turn where the union of supplying names seen at that visit reaches two. This group can be empty or the whole row. It has one sole supplier in common if nonempty. Keep only its shortest $k+1$ turns, since the same eligibility applies to all of them. Encoding these first groups costs at most the logarithm of
$$
 \prod_{j=1}^n\left(1+m\sum_{i=1}^{k+1}\binom ji\right).
$$

Every turn in the second group contains at least one active same-visit turn, possibly itself, before withdrawals. Drop a second-group turn if its span contains second-group turns from $k+1$ distinct earlier visits. Whatever choices were made there, at least one active proper subturn survives $k$ withdrawals. A shortest winning turn thus always survives the compression.

Sort the retained second-group turns by increasing end, breaking ties by increasing start. A nonincreasing subsequence of starts has distinct ends and forms a chain of nested spans. It has length at most $k+1$ by the discard rule. Give each entry the length of the longest such subsequence ending there. In each of these at most $k+1$ layers, starts strictly increase and ends increase weakly. Encode a layer of length $h$ by its $h$ starts, its multiset of $h$ ends and the $h$ supply states. There are at most
$$
 \sum_{h=0}^n\binom nh\binom{n+h-1}{h}(m+1)^h
 \le (m+1)^n\binom{3n}{n}
$$
possibilities. The inequality follows by bounding the upper multiset index by $2n$ and using the binomial convolution. These layers add only $O_{m,k}(n)$ bits. The two products have the same leading logarithm, by summing $(k+1)\log_2 j+O_{m,k}(1)$.

At zero changes use the same layers for the ordinary reduced turn lists separately under each global exclusion. Retain a turn only if it contains at most $k$ other active turns. The same nesting bound applies. Permanent arbitrary subsets of the $n-1$ single links after one fixed common singleton give the linear lower bound.

[Integer check](../../EVIDENCE.md) at 137 links with three sources and one allowed withdrawal gives **1,404 to 2,942 bits** for the original clock with a positive switch allowance. That is an interval of bounds on a fresh encoding. The 10,115 above prices extra information about corrected clocks even after earlier reports have been supplied.
