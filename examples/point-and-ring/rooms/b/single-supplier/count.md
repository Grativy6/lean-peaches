# From the earlier record to a colored path

[Example](README.md) · [Encoder](exclusive.py) · [Counting code](paths.py)

## Question and support

Fix $m\ge3$ possible contributors and $n\ge1$ pressure links. Turns are consecutive nonempty intervals. Different people may not supply copies of the same turn. Initially all links and at least one turn are present. Queries may disable arbitrary links and withdraw all turns from up to two names. There is no additional right to withdraw an individual turn.

For each stretch $I$, let $S_I$ be the union of contributors to turns contained in $I$. Use [the previous exact summary](../two-departures/upgrade.md) $T_k(S)$, which displays the set up to size $k$, then a single overflow symbol. It preserves all answers with at most $k$ names gone. Conversely choose just that stretch of live links. The smallest set of withdrawals that makes the answer fail is the support set itself, or there is no failure within the limit.

The shared old report gives $T_1(S_I)$. Call its overflow entries **ambiguous**. These stretches form an upward-closed set $Z$ under interval containment. No one-link stretch is ambiguous. Dropping the last link of every interval of length at least two identifies the domain of $Z$ with the intervals of $d=n-1$ links, preserving containment. Conversely any upward-closed set on this shorter line can occur, by the construction below.

## What the restriction on suppliers buys

An inclusion-minimal member of $Z$ has two immediate children, formed by deleting either endpoint. Each child has zero or one known name. Their union accounts for all the proper subintervals. It cannot be empty, since just one supplier could be added by the turn on the whole interval.

- **One old name.** There must be a distinct second name on the whole interval. There are $c=m-1$ choices. No third name is possible there.
- **Two old names.** They already determine the pair. The full turn can make the entry overflow at allowance two. There are at most two choices, the pair or overflow.

In $Z$, temporarily mark exactly those cells whose support has size two. These marks form a downward-closed set within $Z$. Two comparable marked cells have identical pairs, so each connected component under comparability has one color.

Now also mark any unmarked minimal cell of $Z$. It must have two old names and a third supporter. Every larger cell containing it already overflows, so each added mark is an isolated component. Every minimal cell is now marked.

A component can be encoded in $c$ colors. Choose its first minimal cell in row order. If the children there supplied one name, send the other name among $m-1$ choices. If they supplied two names, use colors 0 and 1 for the known pair and for the isolated added mark. The latter is possible only when the component has a single cell. The receiver thus recovers the original marks and all pairs. Specific old reports may leave some codes unused.

## Row count

On the shortened line let $z_j$ be the number of ambiguous cells in row $j$, the intervals $[1,j]$ through $[j,j]$ in that order. These cells form a prefix. Its unmarked part has length $t_j$. The constraints are
$$
 0\le t_j\le z_j\le j,\qquad
 t_{j-1}\le t_j,\qquad z_{j-1}\le z_j,\qquad
 z_{j-1}<z_j\ \Longrightarrow\ t_j<z_j.
$$
Use $z_0=t_0=0$. The last rule marks the new minimal cell at every jump. If filling in a minimal mark shortens an unmarked prefix by one, it cannot pass the previous row’s cutoff.

A nonempty marked segment joins the previous row precisely when $t_j<z_{j-1}$. A new component starts precisely when $z_{j-1}\le t_j<z_j$. Indeed each row is a chain, two successive marked segments touching a common column are connected, and a gap in columns separates every earlier row from every later one by monotonicity.

Thus for a given shape an upper bound on the possible updates is
$$
 V(z,c)=\sum_t c^{\#\{j:z_{j-1}\le t_j<z_j\}},
$$
with the constraints above. [The suffix sums](paths.py) count these sequences. Rank by increasing cutoff, then by the new color when needed, then by the rest of the sequence. [The decoder](exclusive.py) undoes these choices. It expects the matching roster and old report, and a label supplied by the encoder.

## Every shape attains its bound

Give Alice all singleton turns. On each minimal ambiguous interval put the other name specified by its component color. These are now genuine marks. Every marked interval contains a minimal mark, and all the minimal marks it contains have the same color. It inherits the required pair without any further input.

Process the unmarked ambiguous cells from short to long. Each already contains at least a pair. If the children give only two names, assign a third person to the full interval. Otherwise add nothing. No interval has received two suppliers. No extra support is visible outside $Z$.

This realizes all $V(z,c)$ reports with the **same** old answers, so the maximum over $z$ is sharp. If Alice is the known first departure, each component’s other name is still recoverable, while unmarked cells retain at least two people. The entire family remains distinct. Relabeling Alice handles any specified first name. The worst price before or after one known departure is therefore identical.

## When both names are known

The single-link entries are already exact. The remaining yes entries on stretches of length at least two form an upward-closed set on the shortened line. There are $\mathrm{Catalan}_n$ possibilities by [the interval count](../withdrawals/labels.md), including the empty set.

To realize every one, alternate Alice and Ben on singleton turns. Every stretch of length at least two already has both names. Give Cara a turn on each minimal desired yes interval. This has no effect on the old report. Once Alice and Ben leave, exactly the desired stretches still work. This proves the bound sharp, even with no duplicates.

## Walk version

Write the upper shape as a word with $z_j$ letters U before its $j$-th D, completing the word with U to get $d$ of each letter. The height, U count minus D count, never exceeds one. Use the same representation for the lower cutoffs $t$. The gap between the two paths is nonnegative. Each excursion from zero corresponds to a component by [the cut argument](../two-departures/walk.md).

There is one new restriction. When an upper U is immediately followed by D, the gap after that U must be positive. To see this, a zero gap there would force both words to have completed $z_j$ up steps and $j-1$ down steps, so $t_j=z_j$. Conversely equality puts the lower word at that very cut. This is exactly the forbidden unmarked minimum.

On row vectors indexed by gap height, let $U$ have diagonal 1 and first upper diagonal $\sqrt c,1,1,\ldots$, let $D=U^\top$, and let $P$ set coordinate zero to zero. Start and finish at $e=(1,0,\ldots)$. Insert $P$ between each U and immediately following D. Every departure from and return to zero contributes $\sqrt c$, giving $c$ per excursion. The resulting scalar equals $V(z,c)$.

For the full shape the word is $(UD)^d$. Define $A=UPD$ and $g_d=eA^de^\top$. There is also a direct formula
$$
 g_0=1,\qquad g_d=c\sum_{s=1}^d \mathrm{Catalan}_{s-1}\,g_{d-s}.
$$
The first connected component occupies a block of $s$ links of the shortened line. Every singleton there is marked. Connectivity requires every adjacent pair there to be marked as well. The remaining choices are precisely a downward-closed set of intervals of length at least three inside the block. Shortening by two gives the Catalan coefficient, with one choice for $s=1,2$.

[All lengths for four or more names](many.md) · [Three names at 137 links](three.md)
