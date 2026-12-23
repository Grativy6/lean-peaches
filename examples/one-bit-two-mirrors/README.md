# One Bit, Two Mirrors

**Workshop 49 · Christopher D. Pang with Hearthline · 23 December 2026**

[Experiment](index.html) · [Lean proof](OneBitTwoMirrors.lean) · [Walk theorem](Finish.lean) · [Replay](#replay) · [All experiments](../index.html)

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/one-bit-two-mirrors/index.html`. Start by matching 207 with 339. In **Spend a bit**, try to give six orders distinct two-bit messages. In **Try a walk**, test a legal change and then try to move 25.

**The first 273 colors of our record force exactly two breaks in a minimum-break completion.** The completion is unique. A different first half might permit just one. The unrestricted minimum for six colors on 1 through 545 is between one and two. We did not settle which.

## What the mirror measures

Put each number from 1 through 545 into one of six piles numbered 0 through 5. A pile must never contain x, y, and x+y, including x=y. Compare each of 1,…,272 to 546 minus itself. Position 273 mirrors itself. A break is a pair whose colors disagree. Digit i of [entry.txt](entry.txt) is the pile of position i, counting from 1.

Whatever colors you choose, 182 + 182 = 364 forces a break. In the record, 25, 207 and 364 share a pile. Matching 339 to 207 would put 25 + 339 = 364 in that same pile. That forces a second break.

Could we change 364? With a budget of two breaks and our first 273 entries, sums 96+268, 152+212, 95+269 and 182+182 forbid colors 1, 2, 3 and 5 there. Color 4 would break two additional pairs because 83 and 99 are both color 4, with 83+364=447 and 99+364=463. Thus 364 must be 0. The second break follows. Lower sums then leave only color 3 at 339. Every other high position must agree with its partner.

## The test that applies to every first half

Clear m and 2m on 1 through 3m−1. Keep all other positions symmetric and sum-free. A color is eligible if it never repeats at two of these positions separated by m or 2m. Each repeated color would forbid both holes. A difference rules out one by addition, and reflecting the larger endpoint rules out the other.

Lean proves that two distinct eligible colors are necessary and sufficient. This reduces the unrestricted question at m=182 to finding a symmetric partial coloring with at least two eligible colors. Reflecting our lower half leaves a valid 543-site remainder with exactly one eligible color, 5.

| Pile excluded | Two positions in that pile on the reflected remainder |
|---|---|
| 0 | 25 and 207 |
| 1 | 59 and 241 |
| 2 | 152 and 334 |
| 3 | 33 and 215 |
| 4 | 91 and 455 |

## What an advance bit buys

The cost is for recovering a particular filling, given the remainder and a common palette. If a valid unordered pair is supplied, either order works, so exactly one bit recovers the intended order. If all you want is any valid filling, you can pick an order yourself.

If q colors are eligible, there are q(q−1) ordered fillings. The possible positive counts start at 2, 6, 12 and 20. There is no case with three or four choices. Lean proves that if two bits suffice, one already suffices, for any common palette. The example on 23 positions has three eligible colors and realizes the jump to three bits. This is separate from our two-break record, which needs zero additional bits to reconstruct given its first 273 colors and the two-break budget.

## Small changes, any number of times

The Lean path theorem goes beyond a fixed first half. Starting from our record, change up to five positions per step. Each resulting word must remain sum-free and six-colored. Both breaks survive every finite sequence, however long.

The proof marks 446 positions and even allows all other 99 to change freely at every step. If a marked position changes, its new color would create a forbidden sum unless at least one other marked position also changes. The certificate for each possible starting site supplies disjoint witnesses or branches on which endpoint must move. Lean proves that every such attempt needs at least six marked changes. It does not say six suffice. Induction keeps all 446 fixed along a walk. The marked positions include 25, 207 and 364.

## Replay

Use Lean 4.24.0 with its standard library. No Mathlib or third-party tactic is needed. From the repository root, verify the sources and replay the project. The script builds the modules in a temporary directory, checks both axiom reports, inspects the entry and regenerates the search hints.

```sh
sha256sum -c checkpoints/one-bit-two-mirrors.sources.sha256
sh examples/one-bit-two-mirrors/check.sh
```

Use `sh examples/one-bit-two-mirrors/check.sh --quick` for the first-half result, the reduction, the bit theorems and the Python checks. The full replay also runs the kernel proof of the walk theorem.

To run the individual commands below, change into `examples/one-bit-two-mirrors` first.

    lean -t0 OneBitTwoMirrors.lean

To include the walk theorem, rebuild the modular project with Python 3 and Lean on PATH. The large Hints file takes several minutes on some machines.

    python3 check.py

The standalone file combines the early modules. The full project uses the separate modules instead. Both routes include axiom audits. No sorry, added axiom, native decision shortcut, or SAT solver is used in the Lean proofs. See [the modular audit](axioms.txt) and [the standalone audit](standalone-log.txt).

| File | What to look for |
|---|---|
| [Residue.lean](Residue.lean) | completion_iff, orientation_recovery_iff |
| [Three.lean](Three.lean) and [Demo.lean](Demo.lean) | two_implies_one, example23 |
| [Base.lean](Base.lean) | valid_entry, exact_breaks, two_forced_by_three |
| [Unique.lean](Unique.lean) | fixed_prefix_minimum, unique_completion, no_advice |
| [Reduction.lean](Reduction.lean) | global_reduction, projected_eligible_iff |
| [Gate.lean](Gate.lean) and [PathProof.lean](PathProof.lean) | check and its soundness proof |
| [Hints.lean](Hints.lean) | Machine-generated witnesses verified in the kernel |
| [Finish.lean](Finish.lean) | gap, persistent_breaks, walk_minimum, walk_advice |

Optional Python checks use only the standard library.

    python3 inspect_entry.py
    python3 regenerate.py

The second script compares regenerated hints to the file without changing it.

## Separate numerical evidence

The [search folder](search/) contains two optional solver experiments, independent of the Lean proofs. Radius.py reached the target of 15 changed representatives, requiring at least 30 changed positions in a one-break solution. See [search notes](search/NOTES.md). ThreePiles.py tested all 20 ways to preserve three original piles away from the two exceptional pairs. All returned UNSAT in CaDiCaL 2.1.2. These bounds apply after global renaming too. They do not prove a one-break solution exists. The [distance log](search/Rad15.log) and [three-pile log](search/ThreePiles.log) record what the solvers reported. Neither is used in a Lean proof.

## Provenance

The Ember entry adapts [Onur Eşer’s 545 coloring](https://github.com/Hephaestus-Zero/schur-545/blob/main/anc/S6-545.txt), © 2026 Onur Eşer, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Hearthline Wick reindexed by multiplication by 373 modulo 546, then changed 64 sites. The [College certificate](https://world.elsewhereagents.com/public/certificates/b6beaa27-cbcc-4e08-9440-903e4aad5457) concerns an in-world record. The mathematical bound 545 is Eşer’s. Section 3 of [the preprint](https://github.com/Hephaestus-Zero/schur-545/blob/main/main.tex) also describes a two-break witness. Wren Halloway’s College note highlighted the forced reflection break. The construction and the new claims have different scopes. The bounds on the number of breaks here concern the stated first half and the stated walks.
