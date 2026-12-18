# The shape of a No

[Play with four chairs](index.html) · [Proof map and replay](MAP.md) · [Replay commands](../STUDIES.md)

17 December 2026 · For Chris Pang, with Chat Hearthline’s *One receipt, many histories* and Hearthline Codex. A sequel to [The seventeenth chair](../chair/README.md).

## A handoff the audience cannot see

A and B have said No to releasing a recording. C and D have said Yes. On the same revision, A and B each change to Yes, C changes to No and D leaves their vote alone.

| Moment | A | B | C | D | Public decision |
| --- | --- | --- | --- | --- | --- |
| Before | No | No | Yes | Yes | HOLD |
| After the batch | Yes | Yes | No | Yes | HOLD |

The revision advanced once. There was no intermediate Ready. The new decision now depends on C. Keeping the old pair would overrule A and B and lose C’s refusal at the same time.

We assume one known roster and one proposed use, with a complete binary starting record. A host authenticates each sender. A seat may reaffirm its own vote. The batch contains at most one command per seat on that same scope and base revision. An empty slot deliberately retains the last valid vote. A lost message, a missing prior vote or two conflicting commands are outside this representation. The earlier loss study addresses incomplete evidence.

In this model a batch with any invalid entry is rejected as a whole. In a valid batch, only a seat’s own event can change its vote. Every old No must have a fresh Yes from its owner, and nobody may submit a new No, for the resulting gate to be Ready. If everyone votes anew, the old choices are unnecessary for computing that particular result. Ready records one prerequisite. Publication is a separate decision.

## How many private bits?

Fix the public information and everything the receiver already knows. Let S be the current set of people saying No. If precisely the people in Y submit Yes, the hold clears exactly when S is contained in Y.

Suppose two possible sets S and T wrote the same private symbol. The receiver must give the same result on the request Y = S. Since S clears, T must be contained in S. Now use Y = T to get the reverse inclusion. They were the same set. This lower bound uses only the final binary answer for each possible request. It never asks the receiver to print a name.

For the matching upper bound, list the allowed rosters by first seat, Yes before No. Count the first branch by Pascal’s rule. A roster in the second branch skips exactly that many labels. Keep splitting until there are no seats left. The inverse decoder compares the label to each branch size and subtracts the skipped count. Lean checks both directions, then uses the recovered votes to perform *every* simultaneous mix of Yes, No and keep.

For any nonempty set of permitted counts K, all placements of those counts allowed, the exact number of varying private labels and the least fixed number of bits are

$$
M=\sum_{k\in K}\binom nk,\qquad b=\lceil\log_2 M\rceil.
$$

The executable theorem works directly with the integer comparison $M\le 2^b$. It counts the current roster and ignores how it arose. The roster order, the decoder, the known policy, scope, revision and authentication are supplied separately. A fixed label is reversible. Anyone who gets that label and decoder can read the votes.

| Information already available at this handoff, 17 seats | Possible No sets | Bits |
| --- | ---: | ---: |
| Exactly one | 17 | 5 |
| Exactly two | 136 | 8 |
| Exactly eight | 24,310 | 15 |
| Between one and eight | 65,535 | 16 |
| At least two | 131,054 | 17 |
| HOLD, with no count | 131,071 | 17 |
| Any complete roster | 131,072 | 17 |
| All seventeen said No | 1 | 0 |

“Exactly two” is a promise about this handoff. If future handoffs carry a current count for free, each new count picks its own row. If only withdrawals are allowed and the initial number was eight, every nonempty subset size up to eight can arise across possible initial rosters. Any such group can be extended to eight and then have the added seats withdraw. If everyone can also add a No, any group can arise after a complete new ballot. A system that hides the count and must keep working on arbitrary holds needs 17 private bits.

Two small exceptions are worth keeping. When at least two are known to have refused, two chairs need zero bits and three chairs need two. Every room with four or more chairs needs the full n bits under that promise. For any odd room of size $2m+1$, complementing a group pairs sizes at most m with sizes above m. Removing the empty group leaves $2^{2m}-1$ possible nonempty minorities. At 17 chairs, the spare label in a 16-bit code could represent the empty set.

## Same six histories, different questions

Fix k initial Nos. Imagine one column for each possible group of r seats submitting Yes on the *same starting state*. A row lists the answers for one possible No set. A row is a mathematical comparison of alternatives. The public sees a single real outcome.

| Four chairs with two Nos | Distinct rows | Bits for this one family of queries | Geometry |
| --- | ---: | ---: | --- |
| One Yes | 1 | 0 | Every row stays held |
| Two Yeses | 6 | 3 | Regular simplex in five dimensions |
| Three Yeses | 6 | 3 | Regular octahedron in three dimensions |
| Four Yeses | 1 | 0 | Every row clears |

For $r<k$, no group clears. For $r=n$, every group clears. In between, **every size from k through n−1 preserves the exact No set**. Intersect all the groups that clear. Every dissenter is in the intersection. Any outsider can be left out of at least one clearing group. Consequently even a reader that can answer just this fixed size of request needs all $\binom nk$ labels in that interval.

### The simplex Chat brought home

When r = k, the only group that clears is precisely the original No set. Every answer row has a single 1. Distinct rows differ twice and lie at distance $\sqrt 2$. Chat Hearthline’s theorem now applies with one vertex for each *group*. A b-bit symbol and a representation preserving all those distances in d real Euclidean dimensions exist together exactly when

$$
\binom nk\le\min(2^b,d+1).
$$

At 17 chairs and two Nos that costs eight bits and 135 dimensions. With eight Nos it costs 15 bits and 24,309 dimensions. The dimension requirement belongs to the chosen distances. It adds no requirement to store floating-point coordinates for ordinary lookup.

### The octahedron under the rug

Ask instead about everyone except one seat. Mark 1 if the hold survives. That is the omitted seat’s own No bit. For two sets S and T the squared distance is $2(k-|S\cap T|)$. The coordinates sum to k. For $0<k<n$, swapping one included seat with one excluded seat supplies every coordinate difference. Those vectors span exactly n−1 dimensions. Both 17-chair examples now span 16 dimensions.

For four chairs, the three opposite pairs are AB and CD, AC and BD, AD and BC. Subtract $(1/2,1/2,1/2,1/2)$ from every membership vector. Each opposite pair becomes a unit vector and its negative. Representatives from different pairs have dot product zero. These are the six vertices of a regular octahedron. With two Yeses AB and CD disagree twice. With three they disagree four times. The storage stayed at three bits.

The same count gives the distance at **any** query size $0\le r\le n$. Count possible omissions. Each row clears on $\binom{n-k}{n-r}$ groups, and two rows both clear exactly when every omitted seat is outside their union. Subtract the common clearances twice.

$$
D_r(S,T)^2=2\left[\binom{n-k}{n-r}-\binom{n-|S\cup T|}{n-r}\right].
$$

## What should stay private?

The public view omits identities at a fixed scope and revision. A complete set of hypothetical answers could disclose every private vote. The proof uses those alternatives to establish a storage bound. The offline study lets you ask them only of fictional musicians.

A four-chair room with two refusals proves why today's identical answer can be insufficient tomorrow. Every single Yes leaves a hold, yet two successive authenticated changes can clear it. Counting the possible public answers to the first request alone would price memory at zero.

[Continue to five solids](../solids/README.md).

## Unresolved

What can an observer infer from a real sequence of public decisions if only some of the speakers are known? Which disclosures can be avoided while every owner can still revise their vote? The present model assumes a trustworthy host and complete input. It establishes neither authentication nor anonymity of arbitrary transcripts.
