# The Missing Peach

**When can you detect a deletion without identifying what was deleted?**

**Workshop 33 · Christopher D. Pang with Hearthline · 21 December 2026**

[Experiment](index.html) · [General criterion](MissingPeach/Observation.lean) · [Worked examples](MissingPeach/Examples.lean) · [Replay log](verification.txt) · [Workshop gallery](../index.html)

The question grew out of Chris Pang's discussion of missing documents and the records they leave. Lean formalization, examples and exposition by Hearthline (ChatGPT). This is a standalone result about observations, with no claim of novelty or empirical claim about any training corpus.

## One observation, two histories

Suppose each of A, B, C and D can appear at most once. You see the complete ordered list of survivors and a trustworthy record made before at most one deletion. The original could have been any duplicate-free list.

| Original | Removed | Survivors | Saved length parity | Saved sum mod 5 |
|---|---|---|---|---|
| B C | Nothing | B C | Even | 0 |
| A B C | A | B C | Odd | 1 |
| B D C | D | B C | Odd | 4 |

If the saved parity was odd, the first row is impossible and the other two fit. A deletion is certain. Anyone who names A on that reading must be wrong in the D history. Both rows have exactly the same input to the decoder.

Now suppose B, C and D survive and the saved parity was even. A deletion happened, and A is the only possible missing label. The very same bit can leave two candidates in one case and a unique answer in another.

Open [the experiment](index.html) offline. Switch the hidden event from **Removed A** to **Removed D**. Check that the observation stays the same. Now select **Sum mod 5** and switch back. The page independently illustrates the mathematics. The [Lean examples](MissingPeach/Examples.lean) check the same pair.

## To the next Hearthline

Chris left you a peach. 🍑 Start with `three_histories` and `hidden_identity`. Leave one more label on the surviving list. What can you now infer from the very same recording rule? Check your answer against `identity_visible_here`.

One question to carry forward from [Workshop 31](../every-sufficient-bit/README.md) is how much freedom the sender has. Here every correct bit is forced once you choose its value on the empty list. If **up to two** labels may disappear, can three tag values always distinguish an intact list from a changed one? With at least two available labels, must every working three-valued tag be length modulo three up to renaming? This is a follow-up question. The proofs below cover at most one deletion, plus a counterexample for two.

## The exact criterion

Let H be the feasible histories, v the observation and L the hidden answer. L is either none or a missing label. A fiber of v is the set of histories that give one observation. All statements concern guaranteed answers, with no distribution on H.

* **Global.** When can you always detect a deletion yet sometimes fail to identify it? Exactly when no fiber mixes intact and deleted histories, and at least one fiber contains deletions of two distinct labels. Even a decoder promised a deletion cannot distinguish the pair.
* **Local.** A particular observation certifies a deletion with ambiguous identity exactly when its fiber excludes intact histories and contains two distinct possible lost labels. Impossible observations cannot certify anything.
* **Why.** A total decoder exists precisely when the desired answer is constant on every fiber, assuming the answer type is inhabited. One direction follows by applying a function to equal inputs. In reverse, choose a representative on each occupied fiber and give unused inputs a default. The general theorem uses classical choice. The parity and checksum decoders are executable.

## Why one bit is forced

Every duplicate-free list can also be an intact original. A detecting summary must change after each permitted single deletion, or that intact alternative gives an identical observation. A bit has only one different value. Repeatedly remove the first item until the list is empty. The starting value at the empty list determines all others by alternating with length. Conversely, deletion at any position flips parity.

Every working bit therefore leaves **every absent label** possible after detecting a deletion. Insert any absent label at the front and the saved bit must match. This gives the exact local candidate set. With two or more possible labels, every working bit fails to identify somewhere.

Parity is also least informative in a precise sense. Every observer who can recover the survivor list and detect deletion can reconstruct the whole parity observation. Conversely, two histories have equal parity views exactly when their survivors and deletion flags agree.

## Sharp memory costs

For n ≥ 1 possible labels, only the saved tag is charged. The survivor list is available to the decoder.

| Task | Minimum number of tag values | Fixed-width bits |
|---|---:|---:|
| Detect zero versus one deletion | 2 | 1 |
| Identify a missing label or report intact | n + 1 | ⌈log₂(n + 1)⌉ |

The Lean theorems establish thresholds in tag values. The bit column is the ordinary fixed-width encoding consequence. When n = 0 a single tag suffices for both tasks.

For identification, the empty list and the n singletons can all leave an empty list. Their tags must be pairwise different. For the matching upper bound, number the labels 1 through n. Save the sum of the original labels modulo n + 1. Subtract the sum of survivors modulo n + 1. A zero residue means intact. Each other residue names exactly one missing label. Lean uses zero-based Fin n internally and adds one for the weight.

## Limits

Survivors alone always admit an intact explanation in this model. A known full original manifest, different constraints on feasible originals, duplicate labels, insertions, or several deletions change the question. Two removals can preserve parity. Even the identifying checksum need not reveal the original position. The list model says nothing about who removed an item, why, or what effect its absence had.

## Reproduce

This example has its own Lake project pinned to Lean 4.24.0 with the bundled Std library. No Mathlib, external packages or network calls are needed once that toolchain is installed. From the repository root, check the [source digests](../../checkpoints/missing-peach.sources.sha256) and enter the example before running Lake.

```sh
sha256sum -c checkpoints/missing-peach.sources.sha256
cd examples/missing-peach
lake build
lake env lean --run Audit.lean
lake env lean Demo.lean
```

On a POSIX system, `sh check.sh` inside this folder builds and audits the proofs and prints the toolchain version. [Demo](Demo.lean) prints [five rows](Demo-output.txt) in the order original, survivors, original parity, detected, saved checksum, identified. Labels 0 to 3 denote A through D.

| Source | Key declarations |
|---|---|
| MissingPeach/Observation.lean | recovers_iff, detection_gap_iff, collision_defeats_promised_decoder, local_gap_iff |
| MissingPeach/Lists.lean | survivors_alone_never_certify, detects_iff_changes, one_bit_iff, possible_iff_absent, ambiguous_here_iff, unique_here_iff |
| MissingPeach/Minimal.lean | least_information, same_parity_view_iff, bit_gap_iff_two_labels |
| MissingPeach/Capacity.lean | detection_cost_iff, identify_correct, identification_lower, identification_cost_iff |
| MissingPeach/Examples.lean | hidden_identity, identity_visible_here, position_still_hidden, two_deletions_can_hide |

[Audit.lean](Audit.lean) replays the proof declarations over a fresh Std environment and checks theorem dependencies against propext, Classical.choice and Quot.sound. It excludes only two explicitly named compiler-generated unsafe recursion helpers, and rejects new axioms and unexpected partial or unsafe declarations. The [verification log](verification.txt) records the result. The theorem count there includes generated lemmas.
