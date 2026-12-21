# Every sufficient bit

**Christopher D. Pang with Hearthline · 21 December 2026**

Companion to [One Edge, One Bit, Review 03](https://github.com/Grativy6/peer-review/tree/b7c83762e02a08561c269eaf9ec8cb709f1997d0/one-edge-one-bit)

[Try the two pairs offline](index.html) · [Workshop gallery](../index.html) · [Four-row exercise](FourRows.lean) · [Main theorem](OneEdge/AllBits.lean) · [Fixed decoder](OneEdge/Fixed.lean) · [Seven labels](OneEdge/Seven.lean) · [Verification](verification.txt)

**The sender says 1. Does the graph have a leaf?** Open the [experiment](index.html) and compare the two highlighted rows. The same message works once with a leaf and once without. Now reverse the colors of one pair. What did the observer need to know?

A bit works exactly when it properly colors the conflict graph. At radius two or greater, every such bit is the leaf flag with one independent choice of orientation per connected component. Even on graphs that participate in conflicts, a sufficient bit can realize all four combinations of sent value and leaf status.

## The experiment

Fix a finite set of names $\alpha$ and a radius $R$. A world is a connected simple graph $G$ on these names, with more than two vertices and maximum degree at most three. A sender sees $G$ and broadcasts one common message. Each observer $o$ has its name and the reading $D_R(G,o)$ consisting of

- its distances to every named vertex,
- the complete neighbor lists of all vertices at distance at most $R$, including edges leaving that radius.

The observer must decide whether exactly one of its neighbors touches a vertex of global minimum degree. Write $X_G(o)$ for this predicate. A neighbor that touches several minimum-degree vertices still counts once.

An encoder $b$ is **sufficient** if there exists a single decoder $d$ such that, for every allowed $G$ and every observer $o$,

$$d(o,D_R(G,o),b(G)) \iff X_G(o).$$

The encoder may depend on the labels. The decoder may depend on the encoder, the label set and the radius. We impose no efficiency requirement. Counts below are of encoder functions, with 0 and 1 distinguished. Decoders can differ on inputs that never occur.

## Which pairs must be separated?

Form the conflict graph $H_R$. Its vertices are the allowed **graphs**. Join $G$ and $G'$ if some **one named observer** has an identical reading in the two worlds and opposite correct answers. They need not differ by just one edge. A coloring of the original vertices of $G$ answers a different question.

**Necessity.** If a conflict gets the same message at both ends, the witnessing observer gets the same three inputs twice. A deterministic decoder cannot give both required answers.

**Sufficiency.** Accept an input $(o,D,m)$ exactly when some allowed graph with reading $D$ at $o$ and message $m$ has $X(o)$ true. A true world supplies its own witness. A false world with a positive witness would form a monochromatic conflict. This gives an explicit logical decoder, even for a message alphabet larger than two.

[Colors.lean](OneEdge/Colors.lean) proves both directions for arbitrary observation and answer functions. [AllBits.lean](OneEdge/AllBits.lean) identifies this model with the published `Fits`, including its choice of one message per graph. For $k$ bits at **any** radius,

$$\mathrm{Fits}(\alpha,R,k)\iff\chi(H_R)\le 2^k.$$

Zero bits work exactly when there are no conflicts. One bit suffices exactly when the graph is two-colorable. It need not use both colors in the edgeless case. At radius one there is a 14-label obstruction to two-colorability. For every fixed $R\ge2$ the original proof gives a one-bit solution for all sizes and a zero-bit obstruction at some size.

## All solutions, without duplicates

Let $\ell(G)$ equal 1 if $G$ has a leaf and 0 otherwise. For $R\ge2$ the original degree decoder makes $\ell$ a proper coloring. Write $[G]$ for the connected component of $G$ in $H_R$.

$$
\boxed{\quad b(G)=\ell(G)\oplus m([G])\quad}
$$

Here $m$ is any Boolean function on the components, and $\oplus$ is XOR. Every sufficient bit has **exactly one** such representation.

On an edge both $b$ and $\ell$ switch, so their XOR stays fixed. Following a walk proves that $b\oplus\ell$ is constant on each component. Conversely, flipping both ends of an edge together preserves their disagreement. The component value is recovered by taking the XOR at any representative.

This gives three useful statements.

- With $c$ components, there are exactly $2^c$ sufficient Boolean encoders. Each isolated graph contributes its own choice. With an empty domain there is one empty encoder.
- Within a component, two graphs get the same bit exactly when their leaf status agrees. Across components, all four prescribed pairs of bit values can occur.
- If a particular observer and reading occur with both possible answers, every world realizing that reading lies in one component. Each world conflicts with a witness for the other answer. For this reading there is a **unique** orientation relating any sufficient bit to leaf status. This is `ambiguous_view`.

The reference coloring can be replaced by any sufficient bit in the generic proof. Thus even at other radii the solution set is empty if the conflict graph is not two-colorable, and otherwise has the same description relative to any reference coloring.

## Seven labels make the distinction visible

Consider labels $0,\ldots,6$ at radius two. The base edges for pair A are

$$01,\ 02,\ 03,\ 12,\ 23,\ 14,\ 45,\ 46.$$

The two graphs differ in the optional edge $56$. Pair B exchanges labels 2 and 3 throughout. Observer 0 always has distance row $(0,1,1,1,2,3,3)$. Within each pair, the visible lists do not change. The reading distinguishes A from B because vertex 1 has list $\{0,2,4\}$ in A and $\{0,3,4\}$ in B.

When the tips are separate, they alone have minimum degree and no neighbor of 0 touches either one. Joining them raises the minimum degree to two. Exactly one neighbor of 0 now qualifies. The answer changes in each pair.

| Pair | Edge 56 | Leaf flag | Component flip | Sent bit | Is 0 in X? |
|---|---|---:|---:|---:|---|
| A | absent | 1 | 0 | 1 | no |
| A | present | 0 | 0 | 0 | yes |
| B | absent | 1 | 1 | 0 | no |
| B | present | 0 | 1 | 1 | yes |

Why can the flips be chosen independently in the **full** graph of possibilities? At a conflict the shared reading has a negative degree-one test and a positive degree-two test. For either diamond and fork, every possible witnessing vertex sees the five lists at labels 0 through 4. These lists fix every edge except $56$. Thus each pair is an entire connected component, even after all other allowed graphs are included.

[Seven.lean](OneEdge/Seven.lean) proves this in `pair_component`. The theorem `all_four` gives a single sufficient encoder realizing all four combinations of leaf status and bit value on graphs incident to conflicts. Neither value determines the other by itself. The two pairs use different labelings, so this example makes essential use of the labeled model. Imposing invariance under relabeling would add a constraint.

## What if observer 0 loses the pair name?

Keep only these four graphs and ask only about observer 0. Within this restricted experiment, seeing the original reading is equivalent to knowing which pair was chosen. Now take away all the observer’s data except the message. Which encodings survive?

Run [FourRows.lean](FourRows.lean) with Lean alone from this directory. The example checks all 16 possible encoders and prints the working ones. Each word lists the sent bits in the order of the four rows above.

~~~bash
lean -DwarningAsError=true --run FourRows.lean
~~~

<details>
<summary>Check your prediction</summary>

| Sent bits | With pair name | With message alone |
|---|---|---|
| 0101 | works | works |
| 0110 | works | fails |
| 1001 | works | fails |
| 1010 | works | works |

Knowing the pair lets the observer reverse one pair independently. Without that information, both pairs must use the same convention. In particular, our displayed encoding 1001 needs the pair name. This exercise concerns a single observer on the four rows. The full proof in [Seven.lean](OneEdge/Seven.lean) justifies the graph facts and shows that all four orientations extend to the full task.

</details>

## If we insist on the published decoder

For each neighbor of $o$, ask whether it touches a vertex of degree $d$. Let $T_d(G,o)$ mean exactly one neighbor qualifies. The original decoder uses $T_1$ on message 1 and $T_2$ on message 0. Radius two reveals all needed degrees. On a cubic graph the correct count is three and the degree-two test counts zero. Both reject.

[Fixed.lean](OneEdge/Fixed.lean) proves that an encoder preserves this decoder exactly when, for every graph, it either sends $\ell(G)$ or satisfies

$$\forall o,\quad T_1(G,o)\iff T_2(G,o).$$

If there are $f$ graphs with this agreement everywhere, exactly $2^f$ encoders keep the original decoder. All such graphs are isolated in the conflict graph. Isolation alone can allow more freedom when the decoder can change. For example, on four labels every graph is isolated at radius two, yet an internal vertex of the four-vertex path distinguishes the two tests.

Cycles and cubic graphs satisfy the agreement condition. In particular, “has a leaf or is cubic” works with the original decoder. The theorem `alternative_keeps` checks it.

## Independent finite check

[enumerate_bits.py](enumerate_bits.py) generates the labeled graphs of orders three through seven, computes the answers directly and groups worlds by named reading. It skips a reading if at most one list is hidden, since every edge then has a visible endpoint. Opposite-answer buckets give the conflict edges. These are Python results at radius two, separate from the Lean proof.

| Labels | Allowed graphs | Conflict edges | Isolates | Components $c$ | Flexible graphs $f$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 0 | 4 | 4 | 1 |
| 4 | 38 | 0 | 38 | 38 | 4 |
| 5 | 472 | 0 | 472 | 472 | 232 |
| 6 | 7,540 | 0 | 7,540 | 7,540 | 1,210 |
| 7 | 150,930 | 1,260 | 148,410 | 149,670 | 14,640 |

At seven labels each nontrivial component is a single edge. This gives $2^{149670}$ encoders if each can have its own decoder, and $2^{14640}$ with the degree decoder fixed. The matching structure observed here is not assumed for larger orders.

## Proof map and replay

| File | Entry points |
|---|---|
| [Colors.lean](OneEdge/Colors.lean) | `Task.sufficient_iff_proper`, `Task.witness_correct`, `Task.bitEquiv`, `Task.classify`, `Task.forced_iff` |
| [AllBits.lean](OneEdge/AllBits.lean) | `fits_iff_encoder`, `fits_iff_chromatic`, `bit_iff`, `all_bits`, `count_bits`, `forced_bits`, `free_bits` |
| [Fixed.lean](OneEdge/Fixed.lean) | `fixed_iff`, `fixedEquiv`, `count_fixed`, `flexible_isolated`, `alternative_keeps` |
| [Seven.lean](OneEdge/Seven.lean) | `conflict_witness`, `Seven.pair_component`, `Seven.independent_pairs`, `Seven.all_four`, `ambiguous_view` |

Run the checks from this chapter’s directory. It has its own [Lean version](lean-toolchain) and uses the pinned dependencies of [Review 03](https://github.com/Grativy6/peer-review/tree/b7c83762e02a08561c269eaf9ec8cb709f1997d0/one-edge-one-bit). You can open `index.html` or run `python3 enumerate_bits.py` without installing Lean.

From the repository root, `sha256sum -c checkpoints/every-sufficient-bit.sources.sha256` checks the files in this chapter. See also the [enumeration output](enumeration.txt) and [replay log](verification.txt).

The standalone exercise carries seven axiom checks of its own. The 18 original Lean modules are included unchanged. The four extension modules are listed above. The recorded run used Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and Formal Conjectures `280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6`. With the pinned dependencies on `LEAN_PATH`, run `bash check.sh`. The script compiles from fresh source with warnings as errors, checks 78 guarded axiom reports in [Audit.lean](Audit.lean) and runs `leanchecker` on all 22 proof modules. The reports allow only subsets of `propext`, `Classical.choice` and `Quot.sound`.

Starting from this directory with Git, Bash, Python 3.10+, Lean via elan and network access, prepare the upstream environment as follows.

~~~bash
set -e
proof="$PWD"
python3 enumerate_bits.py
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

The Python check and offline explorer supply no premises to Lean. The package includes the [upstream license](UPSTREAM-LICENSE.txt) for the adapted formal statement. See Review 03 for the construction and its prior work. No priority claim is made.

**Contributions.** Christopher D. Pang asked whether the leaf flag itself was necessary and proposed proving both directions of the coloring criterion and classifying all solutions. Hearthline (OpenAI Codex) developed the proofs, examples, implementation and checks.
