# Capacity with one, two or three rounds

[Answers for 137](README.md) · [Planner](plan.py) · [Independent search](check.py) · [Three-round Lean clients](Rounds.lean)

## Geometry of the allowed question

Use the coordinator’s ordered classes and the [earlier minimal receipt](../later-bounds/labels.md). For a visible total $b=p+2d$, fixed cutoff $t$ and proposed bounds $u,v$, the answer is yes when
$$
 \min(b-2d,u)+2\min(d,v)\le t.
$$
All proposals apply to the original report. If $t\ge b$ only one future-answer class exists. Otherwise write
$$
 L=\lfloor t/2\rfloor+1,\quad H=\lceil(b-t)/2\rceil,\quad
 s=\max(0,H-L-1),\quad h=H-s,\quad m=\lfloor b/2\rfloor+1-s .
$$
The $m$ positions are numbered from zero in order of increasing original turn. The middle group is counted once. We call the boundary immediately before position $i$ cut $i$.

Every nonconstant question has one interval of no answers. It changes at most twice in cyclic order. Two internal changes are at least $h$ cuts apart. The converse also holds.

- A single cut $i$ can be asked with $(t+2-2i,b)$ for $i\le L$, or $(b,i-h)$ otherwise. The yes side may be reversed.
- A pair of internal cuts $i<j$ with $j-i\ge h$ can be asked with $(t+2-2i,j-h)$. The no interval is $[i,j)$. These are legal because $m\le L+h$ and $h\le L+1$.

We use the same geometry for upper bounds on restricted subsets of positions. For constructions, draw patterns on a longer auxiliary line with cut spacing $h$ and restrict them to the actual positions. A clipped pair leaves a single cut or a constant, both harmless. Restricting a strategy means following its original branches with impossible positions removed.

## Two quantities

Let $U_d(q)$ be the largest length of one consecutive block solvable in at most $d$ rounds and $q$ binary questions on the worst branch. Let $V_d(q)$ be the largest total size of up to two consecutive blocks separated by an arbitrarily large gap. These capacities refer to the cut geometry with fixed $h$. For the two-block constructions below, a gap of at least $h$ unused positions suffices.

With no rounds or no questions either capacity is one. For one batch with $q>0$
$$
 U_1(q)=
 \begin{cases}
 q+1&q<h,\\
 2q&q\ge h,
 \end{cases}
 \qquad V_1(q)=2q .
$$
For the first expression see the one-block argument below with $A=B=1$. For the second, at most $2q$ distinct answer words occur on any ordered list. The $q$ bits change at most $2q$ times around the cycle. To attain that bound on two separated blocks, use $q$ positions on each side. Pair their $q-1$ corresponding internal cuts, then ask one single cut in the gap.

## One block with feedback

For $d=2,3$, try every first batch size $1\le p\le q$. Write $A=U_{d-1}(q-p)$ and $B=V_{d-1}(q-p)$. Then
$$
 U_d(q)=\max_p
 \begin{cases}
 (p+1)A & pA<h,\\
 (2p-1)A+B & pA\ge h .
 \end{cases}
$$

**Upper bound.** A run is a consecutive group with the same first answer word. Each run has length at most $A$ even when the same answer recurs elsewhere. Restrict the remaining strategy to that run to see this.

If $pA<h$, the first $p+1$ distinct internal changes, if they exist, span at most $pA$. Two of them must use the same question, contradicting the minimum spacing. There are therefore at most $p+1$ runs.

Otherwise there are at most $2p+1$ runs. Up to $2p$ runs contain at most $2pA$ positions. If there are exactly $2p+1$, every question changes twice and the two end runs have the same word. Together they can contain at most $B$ positions. Enlarging the gap between two blocks cannot reduce capacity, since it only relaxes the spacing for cuts spanning the gap. Since $B\ge A$, the stated upper bound follows.

**Construction.** For $pA<h$, use $p$ single cuts dividing the line into $p+1$ blocks of length $A$. For $pA\ge h$ and $B=A$, divide into $2p$ blocks of length $A$. Pair boundary number $i$ with number $i+p$ for $i=1,\dots,p-1$ and use a single cut at boundary $p$.

For $B>A$ the two-block capacities below attain $B$ with equal halves. Take a left run of length $B/2$, then $2p-1$ runs of length $A$, then the other half of the two-block case. Pair boundary number $i$ with number $i+p$ for $1\le i\le p$. The distance is $pA$. Each bit changes once going in, then once going out in the same order. The only repeated word is on the ends. Their gap is $(2p-1)A\ge h$. Use the two-block solution there and ordinary one-block solutions everywhere else.

## Two blocks with two rounds

For $1\le p\le q$ now put $A=U_1(q-p), B=V_1(q-p)$. Then
$$
 V_2(q)=\max_p\big((2p-2)A+2B\big).
$$
There are at most $D=2p$ distinct words and at most $J=2p+2$ first-answer runs, counting the blocks separately. A word occupying $k$ runs contains at most $A+(k-1)(B-A)$ positions. For one run this is the ordinary bound. For two or more runs, the last batch has at most $B$ distinct answers on **any subset**, and $B\ge A$. Summing gives an upper bound of $D(2A-B)+J(B-A)$ using the actual numbers of words and runs. Both coefficients are nonnegative, so substituting their maxima proves the claim.

For equality with $z=q-p>0$, each separated block starts with $z$ positions, has $p-1$ internal runs of $A$ positions, and ends with $z$ positions. Pair the $p$ internal cuts of the first block with those of the second in the same order. The two common words are all yes and all no. Each leaves two separated runs of $z$ positions, soluble in one last batch of $z$ questions. The remaining words identify individual runs of length $A$. With $z=0$ use the one-batch solution on $2p$ positions. Equal halves are attained in all cases.

## Convert capacity to minimum questions

Use the least integer $q$ with $U_d(q)\ge m$. Any unused rounds can be skipped. The upper bounds allow the later strategy and its batch lengths to depend on the earlier answers. The constructions fit the same worst-branch convention.

| $m,h$ | Rounds | Capacity with one fewer question | Capacity at the minimum | Minimum |
|---|---:|---:|---:|---:|
| 69, 1 | 2 | 64 | 80 | 9 |
| 69, 1 | 3 | 64 | 96 | 7 |
| 32, 17 | 2 | 20 | 43 | 8 |
| 32, 17 | 3 | 18 | 41 | 6 |

The capacities are sizes of auxiliary layouts. No physical flow or report is invented to fill unused virtual positions. The [Lean file](Rounds.lean) checks the actual three-round decoders on all 69 original turns at both nontrivial caps and the link to every future query. This general recurrence and its attainability are hand proofs.
