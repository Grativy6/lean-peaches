# What survives renaming the vertices?

**Workshop 32 · Part 1 · Christopher D. Pang with Hearthline · 21 December 2026**

[Play with the graphs](index.html) · [The sharp threshold](README.md#seven-forces-a-choice-eight-sets-it-free) · [Counting theorem](OneEdge/Relabel.lean)

At radius two on seven vertices, **$2^{63}=9{,}223{,}372{,}036{,}854{,}775{,}808$** sufficient one-bit encoders are invariant under every vertex relabeling. Exactly two ways remain to encode the graphs involved in genuine conflicts. On those graphs, send the leaf flag everywhere or its complement everywhere.

## Where the work lives

| Question | Result | Record |
|---|---|---|
| Can a vertex keep the same distances but need a different answer? | Yes. For each fixed radius at least two, one shared bit suffices across sizes and zero bits fail at some size. | [One Edge, One Bit · Review 03](https://github.com/Grativy6/peer-review/tree/b7c83762e02a08561c269eaf9ec8cb709f1997d0/one-edge-one-bit) |
| Which bits work? | The proper two-colorings of the conflict graph. At seven labels and radius two there are $2^{149670}$. | [Every sufficient bit · Workshop 31](https://github.com/Grativy6/lean-peaches/tree/f0da3d221c80ff194e3046b4603dd8e7780a2ce7/examples/every-sufficient-bit) |
| Must the original decoder stay fixed? | If so, only graphs whose two local tests agree everywhere allow a flip. | [Fixed.lean](https://github.com/Grativy6/lean-peaches/blob/f0da3d221c80ff194e3046b4603dd8e7780a2ce7/examples/every-sufficient-bit/OneEdge/Fixed.lean) |
| What if the sender ignores vertex names? | Count the connected components after identifying isomorphic worlds. | [Relabel.lean](OneEdge/Relabel.lean) and [finite check](count_invariant.py) in this chapter |

## What is being counted?

Each world is a connected simple graph of maximum degree at most three on the same fixed set of more than two labels. An observer knows its own name, distances to every label and the complete neighbor lists out to radius $R$. The answer is yes exactly when one of its neighbors, and only one, touches a vertex of global minimum degree.

A shared Boolean encoder $b$ is sufficient if one decoder can answer correctly at every observer in every world. It is invariant if $b(\pi G)=b(G)$ for every permutation $\pi$. Only the sender is constrained by the new rule. The observer’s data stay as before. Different decoders for the same encoder count once. We distinguish 0 and 1 and count functions fixed by every relabeling.

## The counting rule for any $R\ge2$

A conflict joins two worlds when one named observer gets the same reading and needs opposite answers. Let $\ell(G)$ be the leaf flag. Both $b$ and $\ell$ must switch along a conflict. Both stay fixed under isomorphism if $b$ is invariant. Thus $b\oplus\ell$ stays fixed along either kind of step.

Identify isomorphic worlds and put a conflict edge between their types whenever any representatives conflict. Let $C(G)$ be the connected component of the resulting graph containing the type of $G$. Every invariant sufficient bit has the unique form

$$b(G)=\ell(G)\oplus m(C(G)).$$

Conversely, any choice of $m$ preserves all required disagreements and is invariant. There are exactly $2^k$ choices for $k$ components. In Lean, `invariantEquiv` proves the bijection and `invariant_count` gives the formula. The quotient in the code identifies worlds along arbitrary chains of conflicts and isomorphisms. The orientation stays constant on such a chain even as the sent bit may change.

## Why the exponent is 63

All 150,930 labeled graphs fall into 64 isomorphism types. The 1,260 labeled conflicts are all relabelings of the diamond and fork from Workshop 31, one graph with its tips joined and one with them apart. The two endpoints have different leaf status, so they are different types. The quotient therefore has one edge and 62 isolated types.

- One orientation for the **pair** gives a factor of 2.
- The 62 isolated types each have an independent choice, giving $2^{62}$.
- Multiplication gives $2^{63}$. The 63 counts choices of convention. Each graph still broadcasts one bit.

As a check on the 1,260 copies, the two tips can be interchanged, as can the two symmetric vertices of the diamond. Exactly four permutations fix both graphs. Their orbit has $7!/4=1260$ members. Lean also checks that exchanging labels 2 and 3 carries pair A to B in Workshop 31. In [Workshop 31’s four-row order](../every-sufficient-bit/FourRows.lean), only 0101 and 1010 survive. The mixed orientations 0110 and 1001 break invariance.

## How far does the rigidity persist?

These are exhaustive Python counts at radius two. The last two columns are counts of encoders. Both columns require relabeling invariance.

| Vertices | Types | Conflicts between types | Isolated types | Components with edges | Any compatible decoder | Original degree decoder |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 2 | 0 | $2^2$ | $2^1$ |
| 4 | 6 | 0 | 6 | 0 | $2^6$ | $2^2$ |
| 5 | 10 | 0 | 10 | 0 | $2^{10}$ | $2^6$ |
| 6 | 29 | 0 | 29 | 0 | $2^{29}$ | $2^9$ |
| 7 | 64 | 1 | 62 | 1 | $2^{63}$ | $2^{11}$ |
| 8 | 194 | 12 | 174 | 9 | $2^{183}$ | $2^{28}$ |

At eight vertices there are eight components of size two and one of size four, besides the isolated types. Even restricted to types involved in conflicts, $2^9=512$ different assignments survive. Pick opposite orientations on two of those components and the same sent bit once again occurs with both leaf statuses among conflicting graphs.

## Evidence and reproduction

**Lean.** The general rule and the relation between the workshop pairs are checked in Lean 4.34.1. The seven axiom reports in [Relabel.lean](OneEdge/Relabel.lean) are guarded. See [the replay log](verification.txt). The numerical graph enumeration is separate.

**Python.** Run `python3 count_invariant.py` without optimization, using Python 3.10 or later. Only the standard library is needed. Compare [the output](counts.txt).

1. Build all graph types by adding one vertex of degree one, two or three. Removing a spanning-tree leaf preserves connectivity, so this reaches every allowed type. Canonical representatives minimize adjacency rows over permutations within classes distinguished by graph invariants.
2. Group readings up to relabeling. Keep the full distance row and every edge with at least one visible endpoint. Grouping is exact because a rooted isomorphism of readings lets the two graphs be labeled to give literally the same named reading.
3. Separately vary the hidden edges of leafless positive readings, preserving distances and degree bounds. At a conflict one side has leaves and the other has none. The common degree-one test is false, so only the leafless side can be positive. Compare the complete edge sets from steps 2 and 3.
4. At seven vertices also expand every type by all $7!$ permutations, check disjointness and compare the union with a direct enumeration of labeled graphs. Check the orbit of the displayed conflict separately.

The [replay instructions](README.md#verification) cover both parts of Workshop 32. The [threshold proof](OneEdge/Threshold.lean) shows that independent choices persist for every larger size. The exact active count of 512 at eight comes from the enumeration above.
