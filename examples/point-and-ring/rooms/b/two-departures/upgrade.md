# An exact price for one more possible withdrawal

[Example](README.md) · [Encoder and decoder](refresh.py) · [Worst case](walk.md)

## Which answers does a summary keep?

There are $m$ possible contributors and $n\ge1$ independently switchable pressure links. A contributor can have multiple turns. A turn can have multiple independent contributors. Each turn requires a nonempty interval of live links. Turning off pressure links is a query and does not erase data.

For every interval $I$, write $S_I$ for the set of contributors supporting at least one turn contained in $I$. No departure queries on pressures occur in this model. At allowance $k$, record
$$
 T_k(S)=\begin{cases}S&|S|\le k,\\ *&|S|>k.\end{cases}
$$
A stretch survives a withdrawn set $W$ if $S_I\not\subseteq W$. For $|W|\le k$, a star always survives. Otherwise use the actual names. For a disconnected mask, test its consecutive runs and take the OR.

To recover each entry from the answers, activate just that stretch. If it never fails the entry is a star. Otherwise the smallest failing set is the exact support, including the possibility of the empty set. Hence equal summaries and equal answers are equivalent.

Summaries combine under union of contributions. A star remains a star under union. Otherwise unite the two name sets and apply the cutoff again. For two batches of withdrawals there is a second identity
$$
 T_{h+k}(S)=T_{h+k}(S')
 \ \Longleftrightarrow\
 \forall W,\ |W|\le h\ \Longrightarrow\
 T_k(S\setminus W)=T_k(S'\setminus W).
$$
After removing up to $h$ names an original star still has more than $k$ supporters. The reverse direction uses the fact that every withdrawal of size at most $h+k$ splits into two batches of the stated sizes. [Renewal.lean](Renewal.lean) checks the set identities, including zero allowances. Apply them to each interval.

## A receiver who already has the old answers

The old allowance is $k$. The new total allowance is $k+1$. Both sides know the same set $H$ of $h$ departed names, with $0\le h\le k+1<m$. The target is the refreshed summary
$$
 T_{k+1-h}(S_I\setminus H)
$$
for all intervals. For $h=0$ it protects the future before any names are known. For $h=k+1$ it protects all remaining link queries.

If the old entry held the exact names, compute the answer directly. An old star has at least $k+1$ supporters. It stays a star except when it had **exactly** $k+1$ supporters including every member of $H$. In that event the new entry is precisely the surviving subset of size $k+1-h$. Call each possible subset a color. The number of colors is
$$
 c={m-h\choose k+1-h}.
$$
For four people and an old allowance of one, the three choices of $h$ give six pairs, three single names or the one empty set.

If $k+1\ge m$, the old record already identifies all supports. With only $m$ possible names, “more than $m-1$” identifies the full roster. That case needs no extra bits.

## Count only the old stars

In the row of intervals $[1,j],[2,j],\ldots,[j,j]$, the old stars occupy a prefix of length $z_j$. Let $t_j$ be the length of that prefix still marked with a star after the update. Both sequences are nondecreasing, with $0\le t_j\le z_j\le j$ and initial values $t_0=z_0=0$.

The rest of the old prefix, $t_j<i\le z_j$, has one common color. Containment of intervals with equal-size surviving sets forces equality of those sets. When $t_j<z_{j-1}$ the color is already determined by the previous row, whose colored portion overlaps the new one. When $z_{j-1}\le t_j<z_j$, choose one of the $c$ colors.

All other entries in that row come directly from old exact sets. Some can themselves become stars under the smaller remaining allowance. Never include those entries in $t_j$.

Ignoring any further constraints imposed by exact old sets gives the upper bound
$$
 W(z,c)=\sum_{0\le t_1\le\cdots\le t_n,\ t_j\le z_j}
 c^{\#\{j:z_{j-1}\le t_j<z_j\}}.
$$
The [walk argument](walk.md) proves $W(z,c)\le W((1,2,\dots,n),c)=G_n(c)$. At the full shape every choice is realized. At each colored cell supply that interval directly by $H$ together with its assigned surviving set. At each remaining star supply it by the full roster. All contained colored cells below a colored cell have the same color, since adjacent overlaps connect them by interval containment. No star can occur below a colored cell. Taking unions of support therefore preserves every requested entry. All these logs give the same old answer on every nonempty mask, even under the allowed earlier withdrawals.

It follows that the **exact worst extra width** is $\lceil\log_2 G_n(c)\rceil$. This is a worst case over shared old records for the given parameters. A specific old record can cost less. Supplying the roster, departed set, chain, cutoff and codebook is outside the count.

## Send and read

For each possible previous cutoff $b$, count completions backwards by summing over $b\le t\le z_j$. Multiply the next count by $c$ if a new color starts and by 1 otherwise. Each row is a suffix sum. At the end there is one completion. Rank by increasing $t$, then lexicographic order on new surviving subsets, then the rest of the rows. Subtracting the same block sizes recovers the choices, using only the shared inputs and label.

[refresh.py](refresh.py) implements this procedure and the simpler update when a full two-batch summary is already on hand. For a nonfull shape the code can reserve unused labels. The decoder assumes a matching sender. It does not authenticate the log or prove that an arbitrary label was honestly generated.

For a fixed known first name the cost still covers every second departure. If the sender will have no further access to the original evidence when a name is announced, use the advance price $h=0$. A new label can restore information only if some source retained it.
