# What Survives Renaming?

**Workshop 32 · Christopher D. Pang with Hearthline · 21 December 2026**

[Experiment](index.html) · [Counting the encoders](Relabeling.md) · [The Lean theorem](OneEdge/Threshold.lean) · [Replay log](verification.txt) · [Workshop gallery](../index.html)

In [Workshop 31](../every-sufficient-bit/README.md) we could reverse the colors of one pair of graphs while leaving the other pair alone. Now give the sender a new rule. **Renaming the vertices must leave the broadcast bit unchanged.** Can the two pairs still use opposite conventions?

## How many encoders survive?

At radius two on seven vertices, only $2^{63}$ of the $2^{149670}$ sufficient Boolean encoders survive the new rule. And if we look only at graphs that participate in a conflict, just **two** assignments survive. At eight vertices that second count jumps to **512**.

The [first result](Relabeling.md) classifies invariant encoders for every radius $R\ge 2$. The numerical counts at small sizes come from a [separate exhaustive computation](counts.txt) at radius two. The [second result](OneEdge/Threshold.lean) proves the precise threshold and persistence at radius two without using the enumeration.

## Seven forces a choice. Eight sets it free.

**Seven is the first size where a bit is necessary. Eight is the first size where two independent conventions for that bit work, even when the sender ignores vertex names. Both properties persist at every larger size.**

| Vertices | What happens on graphs involved in a conflict? |
|---|---|
| At most 6 | There are no such graphs. The observation alone suffices. |
| 7 | There are exactly two assignments. Send the leaf flag everywhere, or reverse it everywhere. |
| 8 and above | Two active graphs can be chosen so that every assignment of bits to them extends to a valid encoder on the entire class. |

Download the [workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/what-survives-renaming/index.html` in a browser. Set the size to 7, then reverse the colors of either pair. Both conventions change together. At 8 the controls separate. Join or cut the highlighted edge and watch the answer change while the displayed distance row stays fixed.

## Precisely what is free?

Fix a set of $n$ labels. A world $G$ is a connected simple graph on those labels, with $n>2$ and maximum degree at most three. The sender broadcasts the same Boolean $b(G)$ to every vertex. Isomorphic graphs must get the same bit.

Observer $o$ knows its own name, its distance to each named vertex and the complete neighbor list of every vertex within two steps, including edges out of that radius. Its answer is yes exactly when **one** of its neighbors touches a vertex of global minimum degree. We count qualifying neighbors, even if one touches several minimum-degree vertices.

A bit is sufficient if there is a single decoder that works for every graph and every observer on that label set. A different choice of encoder may have a different decoder. The labels remain available to the observer.

A **conflict** is a pair of graphs where some one named observer gets the same reading and needs opposite answers. A graph is **active** if it participates in a conflict. Restricting attention to active graphs prevents the arbitrary values on isolated graphs from counting as evidence of freedom. The encoder and decoder must still work everywhere.

Write $\ell(G)$ for the leaf flag. A valid bit and the leaf flag both change across every conflict. Both are preserved by renaming. Thus their XOR is constant along any chain of conflicts and isomorphisms. Conversely, choosing one XOR value per component always works, by [Relabel.lean](OneEdge/Relabel.lean). We call that choice the orientation of a component.

## The three statements Lean proves

[OneEdge.Cut.sharp](OneEdge/Threshold.lean) combines the following for every natural number $n$. Each result also holds on any finite label type of the given size.

1. `active_iff`. There exists an active graph exactly when $n\ge 7$.
2. `freedom_iff`. There exist **two fixed active graphs** $G,H$ such that for every $a,b$ there is a valid encoder $f$ realizing $f(G)=a$ and $f(H)=b$, exactly when $n\ge 8$.
3. `all_four_iff`. There exists **one valid encoder** $f$ for which every pair $(\ell(G), f(G))$ occurs on some active graph, exactly when $n\ge 8$.

The last statement follows by choosing opposite orientations on the two components and taking both ends of each conflict. For that encoder, the bit alone cannot determine leaf status even on the active graphs. The observer can still recover the required answer from its reading and the bit.

## Why the first conflict uses all seven vertices

In a conflict one graph has a leaf and the other has none. Every vertex within two steps has a visible degree, so none of these vertices can be a leaf in either graph. The side with a leaf must answer no. The other side must answer yes using minimum degree two. If its minimum were three, all three neighbors would qualify.

The observer has degree three. If it had degree two, both neighbors would already qualify by touching the observer itself. A differing edge must have **both** endpoints outside the visible radius. A shortest path to either one supplies a vertex two steps away. Counting distinct vertices gives

$$1\text{ observer}+3\text{ neighbors}+1\text{ at distance two}+2\text{ hidden endpoints}=7.$$

At equality, call the vertex at distance two $z$ and the far vertices $x,y$. On the leafless side, $x$ and $y$ can only connect to $z$ and each other. Both edges at each far vertex are forced. Now $z$ has one remaining edge to an observer neighbor $a$. Call the other neighbors $b,c$. If $a$ touched neither of them, $b,c$ would be forced to touch each other, each of degree two, so both would qualify. Hence $a$ touches exactly one, say $b$, and $c$ must touch $b$.

This fixes the leafless graph up to renaming. Every conflict has such an endpoint, so every active graph has the same orientation. The [seven-vertex example](../every-sufficient-bit/OneEdge/Seven.lean) shows the bound is attained.

## Why two choices stay independent

Two different-looking pairs could belong to the same component through a long chain of other conflicts. **The key step is to prove that a conflict cannot leave the first pair or its renamed copies.**

For $n=8+k$, take a core on vertices 0 through 4. Attach a path $4,p_0,\ldots,p_k$ and two tips at $p_k$. Toggle the edge between the tips. Here `01` means the undirected edge between 0 and 1.

| Pair | Core edges | When it works | Observer |
|---|---|---|---|
| A | `01 02 03 14 23 34` | $k\ge 0$ | 0 |
| B | `01 02 04 12 13 23 34` | $k\ge 1$ | 0 |

In A the tips are $k+4$ steps from 0. Joining them removes every leaf. Only neighbor 3 touches a degree-two vertex, namely 2. In B the tips are $k+3$ steps away. Only neighbor 4 touches a degree-two vertex, namely $p_0$. This needs $k\ge 1$ because otherwise $p_0$ is the degree-three fork. In both pairs the toggle preserves the entire reading and changes the answer.

**Closure.** Any observer witnessing a conflict involving A must be in the core. Path interiors and tips have degree at most two. The fork either sees a leaf or has at least two qualifying neighbors. From any core observer, the entire core lies within two steps, so all lists in the core are fixed. Outside it, each vertex needs a predecessor one distance layer nearer. Once the core edges are fixed, the path supplies only one candidate at each step. An edge skipping a layer would change a distance. Only the two tips share a layer outside the core. Therefore the only undecided edge joins those tips. [ClosedTail.lean](OneEdge/ClosedTail.lean) proves this for arbitrary path length. [Separate.lean](OneEdge/Separate.lean) extends closure to all isomorphic copies.

**Separation.** A has at most four vertices of degree three. B has at least five. At $n=8$ a [separate example](OneEdge/Eight.lean) takes the place of B. Its edges are `03 12 14 23 35 46 47 56 57 67` with optional edge `02`. Observer 6 has distance row $(3,2,3,2,1,1,0,1)$ in both worlds. Joining 0 to 2 eliminates the leaf at 0 and makes 4 the unique qualifying neighbor. The joined graph has six vertices of degree three.

The degree counts put the second example outside A. Closure keeps it outside through every chain of conflicts and renamings. We can choose one orientation on all copies of A and independently choose another on the rest of the class. This proves the threshold without asserting a formula for the total number of components.

## Reading map

| Part | Source |
|---|---|
| The original broadcast problem and one-bit decoder | [Review 03](https://github.com/Grativy6/peer-review/tree/b7c83762e02a08561c269eaf9ec8cb709f1997d0/one-edge-one-bit) |
| Every sufficient bit as a proper coloring | [Workshop 31](https://github.com/Grativy6/lean-peaches/tree/f0da3d221c80ff194e3046b4603dd8e7780a2ce7/examples/every-sufficient-bit) |
| Invariance and arbitrary chains | [Relabel](OneEdge/Relabel.lean) |
| Definitions and transport between label sets | [CutTools](OneEdge/CutTools.lean), [Carry](OneEdge/Carry.lean) |
| The lower bound, forced shape and separation criterion | [Small](OneEdge/Small.lean), [Shape](OneEdge/Shape.lean), [Separate](OneEdge/Separate.lean) |
| The infinite families and proof of closure | [Tail](OneEdge/Tail.lean), [Valence](OneEdge/Valence.lean), [Switches](OneEdge/Switches.lean), [ClosedTail](OneEdge/ClosedTail.lean) |
| Separation and the special case at eight | [Heavy](OneEdge/Heavy.lean), [Eight](OneEdge/Eight.lean) |
| Sharp thresholds and all four combinations | [Threshold](OneEdge/Threshold.lean) |

## Verification

The [recorded run](verification.txt) used Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and Formal Conjectures `280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6`. The [replay script](check.sh) combines the 22 unchanged modules in [Workshop 31](../every-sufficient-bit/OneEdge) with the 13 new modules in [this chapter](OneEdge). Keep the two directories side by side. The script compiles in a fresh temporary directory with warnings as errors, runs 162 guarded axiom reports in [Audit.lean](Audit.lean) plus seven in [Relabel.lean](OneEdge/Relabel.lean), then replays all 35 modules with `leanchecker`. The guards allow only subsets of `propext`, `Classical.choice` and `Quot.sound`.

From the repository root, run `sha256sum -c checkpoints/what-survives-renaming.sources.sha256` to verify the chapter and all shared Lean sources against [the manifest](../../checkpoints/what-survives-renaming.sources.sha256). The proof has its own [Lean version](lean-toolchain).

With the pinned dependencies on `LEAN_PATH` and Lean on `PATH`, run `bash check.sh` in `examples/what-survives-renaming`. To prepare a separate upstream checkout, start in that same directory with Git, elan and network access available.

~~~bash
set -e
proof="$PWD"
upstream=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git "$upstream"
cd "$upstream"
git checkout --detach 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6
lake exe cache get
lake build +FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination \
           +FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching \
           +Mathlib.Combinatorics.SimpleGraph.Metric \
           +Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex \
           +Mathlib.SetTheory.Cardinal.Finite
lake env bash "$proof/check.sh"
~~~

**Optional finite check.** Run `python3 count_invariant.py` with Python 3.10 or later and compare [counts.txt](counts.txt). The separate enumeration finds one active component at seven and nine at eight, yielding 2 and 512 possible assignments on active graphs respectively. The extra choices on isolated types contribute to the totals `all`. The column `fixed` concerns the original fixed decoder. Neither the enumeration nor the explorer supplies premises to Lean.

**Contributions**

Christopher D. Pang asked how many sufficient encoders survive relabeling, whether eight is the first size where independent choices return and whether they persist. Hearthline (OpenAI Codex) developed the constructions, proofs, enumeration and interactive examples. Workshop 31 contains the [upstream license](../every-sufficient-bit/UPSTREAM-LICENSE.txt) for the adapted formal statement.
