# Count the consecutive pieces that can survive a visit

[Examples](README.md) · [Planner](visits.py) · [Independent checks](MAP.md)

## The geometry

Use the coordinator's ordered classes of the earlier [update rule](../later-bounds/labels.md). Write $t$ for the largest total accepted at the current cap. A report with $b\le t$ needs no questions. Otherwise set
$$
 L=\lfloor t/2\rfloor+1,\qquad H=\lceil(b-t)/2\rceil,\qquad
 s=\max(0,H-L-1),\quad h=H-s,\quad m=\lfloor b/2\rfloor+1-s.
$$
The $m$ distinct future answer patterns are ordered by increasing original turn. Number the positions from 0. A cut at $i$ lies immediately before position $i$.

A question changes answer at most twice, including the last-to-first edge of a circular reading of this list. The negative replies form one interval. Two internal changes are separated by at least $h$ cuts. Conversely any single internal cut is legal, and any two internal cuts $i<j$ with $j-i\ge h$ are legal. A pair is implemented by $(t+2-2i,j-h)$, and a single cut by $(t+2-2i,b)$ if $i\le L$, otherwise $(b,i-h)$. In particular $m\le L+h$ ensures a pair never needs a negative pressure allowance. See the [earlier derivation](../batch-questions/capacity.md).

We can therefore plan on a line with single cuts and paired cuts separated by at least $h$. Restriction to a subset preserves the property. Inserting space between two groups preserves it too. For instance, if a question is negative on a proper internal block of the surviving positions, place its first cut immediately after the preceding position and the other immediately before the following position. This maximizes their distance. An end block needs only a single cut, possibly with the bit reversed.

## State of the calculation

Let $C(k;\ell;q)$ be the largest number of positions solvable in **at most $k$ consecutive pieces** with arbitrary gaps between pieces, a finite ordered list of remaining visit limits $\ell$, and at most $q$ questions on every path. Here $k\ge1$. Maximize over the lengths of the pieces and over all choices of their spacing. A construction attaining the count will work with gaps of $h$ unused positions. The initial report has one piece.

The desired answer is the smallest $q$ for which $C(1;\ell;q)\ge m$. With no visits or no remaining questions the capacity is 1. Dropping the current visit is an option. If the next visit allows $w$ questions, try every $1\le p\le\min(w,q)$. For this choice write
$$
 F(j)=C(j;\operatorname{tail}(\ell);q-p),\qquad A=F(1).
$$

* If $k=1$ and $pA<h$, the capacity for this choice is $(p+1)A$.
* Otherwise take the maximum of
$$
 \sum_{i=1}^{2p}F(1+e_i),\qquad
 e_i\in\mathbb N,\qquad \sum_i e_i=k .
$$
  When $pA<h$, at least two of the $e_i$ must be positive. The maximum depends only on the parts, so [visits.py](visits.py) tries unordered integer partitions and fills unused entries with zeros.

Take the greatest result among all choices including skipping the visit. This recursion is finite. Along a branch the piece allowance grows by at most one per visit. Earlier caps on variables, labels and cuts do not need to be stored anew at every step. The planner uses the original $m,h$ geometry for all questions.

## Why more positions cannot fit

For a fixed batch, call a maximal consecutive stretch with a single reply word a run. Inside one original piece its length is at most $A$, even if the same word occurs elsewhere. Restrict the remaining strategy to that one run to see this.

If $pA<h$, one piece can have at most $p$ internal word changes. Otherwise the first $p+1$ changes span at most $pA$ and one of the $p$ questions changes twice within that span. This contradicts the minimum spacing. It proves the first case.

For the general case, circle the list and divide it at the changes of the whole reply word. With $p$ questions there are at most $2p$ changes. If the word is constant this batch can be skipped. Otherwise there are $J\le 2p$ circular arcs of constant word. Even if a word appears on two different arcs, we can upper-bound by treating those arcs separately.

Mark every gap between the original consecutive pieces, including the seam from last to first. There are at most $k$ marks. An arc containing $e$ internal marks consists of $1+e$ ordinary consecutive pieces or fewer. Its capacity is at most $F(1+e)$. A mark at a change costs nothing in this count. Pad the list to $2p$ arcs and allocate any unused marks. Capacities are nondecreasing in the piece allowance.

The one subtlety is when $pA<h$, $k\ge2$ and all $k$ marks fall inside one arc. If $J=2p$, all changes would have to be internal to a single original piece. That contradicts the previous bound of $p$. If $J<2p$, split that arc at one of its internal marks into two groups. This uses one spare arc and releases the mark at the split. Choose the split so the two groups each retain a mark when $k\ge3$. For $k=2$ place the released mark on the side without one. Restriction to either group can only help. When fewer than $k$ marks had been used in the first place, an unused mark can supply the second positive entry. This proves precisely the stated restriction.

## Why the counts can be reached

We describe a layout, by induction, with no more than $k$ pieces and with at least $h$ empty positions in each required gap. Larger gaps remain usable. A smaller report can occupy a prefix, with constant questions omitted.

1. For the short single-piece case, put $p$ single cuts between $p+1$ runs of length $A$.
2. If $A=1$, no informative later question remains. In the general case use $2p$ positions. Pair cut $i$ with cut $i+p$ for $1\le i<p$, plus a single cut at $p$. If $p<h$, make a gap of $h$ unoccupied positions in the middle, allowed here because $k\ge2$.
3. Otherwise place $2p$ child layouts around a circle, one of size $F(1+e_i)$ for each entry. Choose an entry with a positive part for the outside child. Cut it into a nonempty prefix and suffix at one of its internal gaps. If it has no gap, split it between two positions, which is possible since $A\ge2$. Put its prefix first on the line and its suffix last. Its intervening space will provide that gap. All other gaps remain as required. This uses at most $k-1$ gaps on the line.
4. Pair the first of the $2p$ boundaries with boundary $1+p$, the second with $2+p$, and so on. Each pair surrounds $p$ whole child layouts. If $pA\ge h$, these already provide the required distance. Otherwise put a second positive-part child opposite the outside child, with at least one internal gap. Add a gap there if the layout did not already need one. Every pair spans that child and its gap. In both cases the two ends of the outside child are separated by at least $h$ unused positions when that child is revisited.
5. The bits switch once each and then switch back in the same order. The only repeated word is the one on the two ends. Each remaining query problem has exactly its original order and at least its required separations, so the inductive strategies apply. The receiver can choose a different next batch size on each branch.

There is no need to search for a minimum larger than $m-1$ when a solution exists. In a visit producing $j$ distinct words, select questions that successively refine the current partition until all $j$ words are distinguished. At most $j-1$ are required. Each surviving group has at least $j-1$ fewer possibilities than the parent unless the batch is constant, in which case it can be skipped. This also explains why minimizing total questions does not require keeping redundant tests.

## A worked limit on fixed lengths

For total 158 at cap 288 there are 80 positions with $h=4$. First visits are limited to one question each. One missing early visit would leave at most $2\cdot6\cdot6=72$ possibilities. After two binary queries there are at most four answer groups and at most seven runs. The first query adds at most two changes and the two possible second queries each add at most two. A single group has at most three runs, since each answered query can remove at most one middle interval.

For a remaining group of $k$ runs, the last batch of $z=2,3$ questions handles $z+1$ consecutive positions or at most $2z$ arbitrary positions. At most $k$ extra pieces are available to the preceding batch. The general bound gives the following numbers.

| Last two visit lengths | One run | Two runs | Three runs | Upper bound for k runs |
|---|---:|---:|---:|---:|
| 2 then 3 | 18 | 20 | 22 | $16+2k$ |
| 3 then 2 | 19 | 20 | 21 | $18+k$ |

Thus committing to the first order gives at most $4\cdot16+2\cdot7=78$. The second gives at most $4\cdot18+7=79$. With a choice after the first two answers, the upper bounds become 19, 20 and 22. To cover 80 with at most four groups and seven runs requires exactly two one-run groups, one two-run group and one three-run group. The [worksheet](try.html) attains these sizes.

The [Lean check](Eighty.lean) verifies all 80 decodings, the count cap's numerical cutoff, and the final counting implications under these geometric estimates. The recurrence and its geometric proof here are mathematical arguments.
