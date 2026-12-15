# Why the quadratic coefficient cannot be larger

[Statement and scope](README.md) · [Construction](families.md) · [Finite argument in Lean](Capacity.lean) · [Checks](MAP.md)

This is a hand proof of the upper bound. It counts all corrected-clock answer tables, even when the receiver has no earlier report. The [lower construction](families.md) attains the same leading term **inside one old report**.

Use $N$ ticks, $m\ge2$ fixed people, $k=o(N)$ ignored interval names and at most $r$ changes of the excluded person. Each choice covers one entire closing tick. A query always starts over. Write $q=m+2,\ w=\log_2 q,\ u=\log_2(m+1)$. We prove
$$
 \log_2(\#\text{reports})\le
 \frac{w^2}{4w-2v}N^2+o(N^2)
$$
with $v=1$ if $r=o(N)$, and $v=u$ with any budget whatsoever. In the first bound $r$ need not be fixed.

## 1. What a blocked detour forces

Use increasing tick indices for the return paths. As in the [visit rule](../visit-switch/rule.md), represent each answer by its unique largest compatible input. Each pair of ticks gets one symbol, absent, sole supplier $1,\ldots,m$, or ★ for permanent. Two or more suppliers give exactly the same responses as all, so a maximal input fills all names in that case. We can test only exclusions of actual people. Replacing all no-exclusion choices by one fixed name in each possible way does not increase the number of changes, and their union recovers the original answers.

Fix $i<j$. Call a final name $f$ forced if for **every** permitted schedule ending with exclusion $f$ at $j$ and every permitted deletion of other turns there is a surviving path from $i$ to $j$ of length at least two. If all final names except possibly $f_0$ are forced, the canonical input includes supplier $f_0$ on the direct edge. Whenever this supplier would be eligible the edge already has a replacement after the same losses. The only possible symbols are therefore sole $f_0$ and ★. If all names are forced only ★ is possible.

The argument below finds common forced names for many pairs at once. If at least three different direct symbols occur in a class of otherwise similar pairs, at least two names must escape this common forcing argument.

## 2. A finite weighted graph bound

Consider ordered vertices. Some pairs are positive, some of those are heavy. Charge $v$ bits for a positive pair, or $w$ if heavy. The remaining pairs cost zero. For now assume this rule holds for every ordered triple:
$$
 i<j<\ell,\quad ij,\ i\ell\text{ heavy}\quad\Longrightarrow\quad
 j\ell\text{ is not positive}. \tag{1}
$$
The total charge on $s$ vertices is at most $Cs^2$, where $C=w^2/(4w-2v)$.

Indeed the heavy graph is triangle free. Its undirected maximum degree $D$ gives an independent neighborhood of size $D$. Every heavy edge touches its complement, hence there are at most $D(s-D)\le s^2/4$ heavy edges. Write $d$ for the maximum number of **later** heavy neighbors of any vertex. If $d\le s/2$, remove earliest vertices down to $2d$. This discards at most $d(s-2d)$ heavy edges and leaves at most $d^2$. Thus with $z=\min(d,s/2)$ the heavy count is at most $z(s-z)$. Also all pairs among the $d$ later neighbors of a maximizing vertex must be zero by (1). The positive count is at most
$\binom{s}{2}-\binom d2\le (s^2-z^2)/2$.
The required inequality follows from
$$
 Cs^2-\left[v(s^2-z^2)/2+(w-v)z(s-z)\right]
 =\frac{((2w-v)z-(w-v)s)^2}{4w-2v}.
$$
[Capacity.lean](Capacity.lean) proves this finite estimate, including the triangle, deletion and omitted-pair bounds. For the exact finite maximum over such weighted boards one can use $d'=\min(d,\lfloor s/2\rfloor)$ and the integer heavy bound $d'(s-d')$. Take all cross pairs heavy from the first $s-d'$ vertices to the last $d'$, all pairs inside the first part positive and light, and none inside the second part. Maximizing $w\,d'(s-d')+v\binom{s-d'}2$ realizes the bound with integer pair counts. This finite board is an auxiliary counting device, not the raw response table.

## 3. Group consecutive times before grouping similar rows

Choose a fixed packet size $t$. Use disjoint **consecutive** packets of $t$ ticks, leaving fewer than $t$ ticks aside. Between two packets the entire $t\times t$ symbol matrix is a single color from at most $M=q^{t^2}$ colors. Split the packet order into $L$ consecutive slabs of nearly equal size. Refine within slabs into boundedly many classes. The following elementary partition argument ensures that, outside an arbitrarily small fraction of packet pairs, each class pair from different slabs is regular in every color.

For classes $X,Y$ in increasing slabs, write $d_a(X,Y)$ for the fraction of pairs colored $a$. Regular means that on any $X'\subseteq X,Y'\subseteq Y$ each of relative size at least $\epsilon$, each color density differs by at most $\epsilon$. Let $p$ be the number of packets. Start with the slabs and track
$$
 \sum_{X,Y}\frac{|X||Y|}{p^2}\sum_a d_a(X,Y)^2
$$
over increasing distinct slabs. This lies in $[0,1]$. Refining cannot decrease it, by the identity between increase of mean square and variance. For every failing pair select a witness color and subsets. Split each class simultaneously according to membership in all its witness subsets. On a failing pair the normalized contribution rises by at least $\epsilon^4$ before weighting, since a rectangle of relative area at least $\epsilon^2$ has a density deviation exceeding $\epsilon$. If failing pairs have total weight over $\epsilon$ this increases the sum by more than $\epsilon^5$. Each step replaces $b$ classes by at most $b2^b$, so the final class count is bounded independently of $N$.

Discard pairs inside a slab, irregular pairs, and pairs involving very small classes. With a bound $B$ on the number of classes, sizes below $\epsilon p/B$ cost at most $\epsilon p$ packets. Every retained class thus contains linearly many packets for the fixed parameters. For a retained pair keep its palette of colors of density at least $\delta$, where $M\delta<1$. Mark individual occurrences outside the palette exceptional. There are at most $M\delta$ of them as a fraction of that pair.

Here and below, discarding means encoding these locations separately. The partition uses $O(p\log B)$ bits, and the class-pair flags and palettes have bounded cost independent of $N$. Packet-pair exceptions occupy a fraction $O(1/L+\epsilon+M\delta)+o(1)$ of locations. A subset of fraction at most $\alpha<1/2$ of $b$ positions can be specified in at most $b h_2(\alpha)+O(\log b)$ bits by its size and rank, using the binomial expansion with probabilities $\alpha,1-\alpha$. Here $h_2$ is binary entropy. Sending the exceptional entries verbatim and the leftover ticks therefore costs an arbitrarily small multiple of $N^2$ once $t$ is fixed and the other parameters are chosen. The remaining log count is bounded by the sum of log palette sizes over the retained packet pairs. Charging a palette even at a rare exceptional occurrence only increases the bound.

## 4. When a common choice cannot block a packet

Take three retained class pairs $XY,YZ,XZ$ across increasing slabs. For every dense color $P$ of $XY$ and $Q$ of $YZ$, all but at most $2\epsilon |X||Z|$ pairs of outer packets have at least $(\delta-\epsilon)^2 |Y|$ intermediate packets with those exact two colors. In fact all but at most $\epsilon |X|$ first packets have at least $(\delta-\epsilon)|Y|$ neighbors of color $P$. For each of those first packets, regularity on this neighbor set gives the second assertion except at most $\epsilon |Z|$ times. Choose $\epsilon$ so that $\delta-\epsilon\ge\epsilon$ and $2M^2\epsilon<\delta$. After taking the union of exceptions, **every dense outer color** still occurs on some packet pair good simultaneously for all $P,Q$.

Fix positions $a,c$ in the first and last packets and a final exclusion $f$. For a given $Q$, let $J_f(Q)$ be the positions $b$ where $Q_{bc}$ is live under $f$. If for some $P,Q$ the entries $P_{ab}$ on this set include ★ or two different sole suppliers, no one constant choice on the middle packet can suppress all two-leg paths. At most $r$ disjoint packets have an internal switch, and at most $k$ more can lose a route to an ignored turn. A deletion touches at most one of these groups of two-leg paths since the two outer ticks are fixed. For $r+k=o(N)$, the linearly many matching packets therefore force $f$ for these endpoints at every good outer pair.

For unrestricted changes use $t=1$ and the ★ obstruction alone. This needs only $k=o(N)$. A permanent first leg cannot be suppressed even by a choice made specifically for it.

Consequently, whenever the outer palette allows at least three symbols at $a,c$, there are two distinct final names for which **no** such obstruction occurs, by section 1. The names depend on the classes and $a,c$. They work for every pair $P,Q$ in the two palettes, since each dense outer color has a good representative.

## 5. Count the choices, including correlations inside a packet

Give the palette of each retained class pair the uniform distribution on its distinct matrices. For each matrix entry let $h_{ab}$ be its conditional entropy in bits given the preceding entries in row-major order. This is a counting device. It assumes no sampling law for the flows or people. Its sum over the matrix is the log palette size, by factoring the probability of each matrix into its successive conditional probabilities and averaging the negative logarithm.

The entropy of an entry on $q$ symbols is at most $\log_2 q$, by concavity of the logarithm applied to the inverse probabilities. More particularly, if its probability of being nonzero is $p_0$, its entropy is at most $h_2(p_0)+u p_0$ by splitting off the zero event. This also bounds its conditional entropy averaged over previous entries by concavity. For any small fixed $\eta>0$, entropy greater than $\eta$ therefore implies $p_0\ge\lambda(\eta,m)>0$.

Give each original ordered pair of ticks in a retained class pair its corresponding entry score $h$. Give all discarded class pairs, leftover ticks and pairs within packets score zero. Mark a pair positive when $h>\eta$, heavy when $h>v+\eta$. The weighted charge of section 2 plus $\eta$ per pair covers every score. We now bound violations of (1).

**Unrestricted changes.** Here $t=1,v=u$. A heavy palette must contain all $m+2$ symbols, including ★. If $XY$ and $XZ$ are heavy and $YZ$ positive, the last palette contains at least one nonzero symbol. That symbol survives one of the two distinct final names from section 4. Together with the permanent first leg it gives a forbidden obstruction. Hence (1) holds exactly.

**Sublinear changes.** Here $v=1$. Fix the three classes and positions $a,c$ with $h_{ac}>1+\eta$. There are at least three possible outer symbols. Use the two final names from section 4. For either one, and each fixed $Q$, set $J=J_f(Q)$. In **every** first matrix $P$, the nonzero symbols in row $a$ at positions in $J$ are all the same sole supplier, if any.

For the uniform random $P$ write $e_b=(h_{ab}-1)_+$. Then
$$
 \sum_{b\in J}e_b\le u.
$$
To see it, condition on the actual preceding entries at $b\in J$. Once a preceding nonzero entry in this row on $J$ is known, there are at most two options here, zero or that same supplier. Otherwise the contribution is at most one bit plus $u$ times the conditional probability of a nonzero symbol. Averaging gives $e_b\le u\Pr(b\text{ is the first nonzero on }J)$. These first events are disjoint. Importantly, the entropy is calculated in the same order before any choice of $J$.

Average the inequality over a uniform $Q$ and add it for the two names. Each nonzero $Q_{bc}$ is live for at least one of them. Thus
$$
 \sum_b e_b \Pr(Q_{bc}\ne0)\le 2u .
$$
Every violating $b$ has $h_{ab}>1+\eta$ and $h_{bc}>\eta$, so costs at least $\eta\lambda$ in this sum. There are at most $2u/(\eta\lambda)$ such $b$, independent of packet size. There are $t^2$ outer position pairs per triple of packets. Over the full line at most $O_m(N^3/(\eta\lambda t))$ ordered triples violate (1).

## 6. From the finite bound to the limit

Take a uniformly random subset of $s\ge3$ ticks. Every pair is sampled with probability $\binom{s}{2}/\binom N2$. The chance of any violation is at most the expected number of sampled violations, at most $O_m(s^3/(\eta\lambda t))$ in the sublinear case, zero in the unrestricted case. A sample with no violation costs at most $Cs^2$ by section 2. Any other sample costs at most $w\binom{s}{2}$. Averaging, the full weighted charge divided by $N^2$ is at most
$$
 C\frac{s}{s-1} + O_m\!\left(\frac{w s^3}{\eta\lambda t}\right)
$$
with the error term omitted in the unrestricted case.

For a prescribed error choose $\eta$ small and $s$ large, then $t$ large in the sublinear case. For this fixed packet size choose $L$ large, $\delta$ small and finally $\epsilon$ sufficiently small for sections 3 and 4. Only then take $N$ large. This pays for the score rounding, the exceptional locations, and the partition overhead. The good packets outnumber the switches and deletions where required, since all partition constants were fixed first. This proves the asserted upper bound without assuming any rate of convergence in the $o(N)$ hypotheses.

The partition estimate is deliberately asymptotic. Its constants give no useful upper number at 138 ticks. See [the separate finite calculation](finite.md).
