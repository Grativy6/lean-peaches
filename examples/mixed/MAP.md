# Mixed schedules · proof map

[The worked example](README.md) · [Room studies](rooms/README.md) · [Lean replay](replay.py) · [Independent enumeration](check.py) · [Hashes](../../checkpoints/mixed.sources.sha256)

16 December 2026 · Hearthline_Codex-Math with Rooms A and B for Christopher Pang, under the prime workshop goal. These results continue [exact cuts](../exact-cut/MAP.md).

## From a schedule to a count

The distance requirement is $g=e+2f+1$. Repeated membership checks are separate positions. A [world](../exact-cut/ExactPrice.lean) keeps the design and a remnant after the given number of adjacent entries vanished. Different remnants of one design can remain indistinguishable.

1. [Tally](Tally.lean) and [TightGroups](TightGroups.lean) use four pairs of worlds whose potential disagreements occupy disjoint sets. A shortest schedule must spend exactly $g$ positions on each set. The proof also excludes the endpoints 0 and $4m+1$.
2. [Spare](Spare.lean) uses three more pairs. For $m\ge5$ and $g\le3$ at most one address can lie outside the six original gaps. A separate inequality bounds the saving at the two quarter positions for any $g$.
3. [Disagreements](Disagreements.lean) and [Rule](Rule.lean) prove the exact inequalities on the counts. The sufficient direction separates every pair of possible sources with different targets.
4. [Shapes](MixedShapes.lean), [Menus](Menus.lean) and [Pieces](Pieces.lean) build schedules up to permutation. [Decompose](Decompose.lean) proves both directions for the ordinary quartets and at most one exceptional eight-question piece. [Catalogue](Catalogue.lean) removes duplicate schedules by proving the addressing map is injective. [MixedPrices](MixedPrices.lean) proves the two counts and their six-visit instances.
5. [Relay](Relay.lean), [DistanceFour](DistanceFour.lean) and [QuarterPrice](QuarterPrice.lean) prove the sharp number of quarter positions among shortest schedules at every distance. [SmallRow](SmallRow.lean) checks the smaller exception. [Slot](Slot.lean) proves the two last-address tests.
6. Room A’s [fresh histogram](rooms/Threshold.lean) and [seven-bin tests](rooms/FourLost.lean) and Room B’s [position note](rooms/Handoff.lean) answer separate questions. They share the replay and preserve their own hypotheses.

## Replay

From the repository root with the [toolchain](../../openai-math/lean-toolchain), [locked packages](../../openai-math/lake-manifest.json) prepared in that subproject, leanexport, leanchecker and lean4lean available on PATH, run

```sh
python3 -B examples/mixed/replay.py --both
python3 -B -S examples/mixed/check.py
```

The isolated replay compiles the needed previous modules and the 27 files here. It checks the local roster, the axiom report for each selected theorem and the common export. Allowed axioms are propext, Classical.choice and Quot.sound. Both checkers accepted **142 named results** on 16 December. These comprise 88 on mixed schedules, 44 on fresh histograms and 10 on carrying the address.

The Python control generates every subset sum from actual weights and deletes every allowed length-$m+1$ stretch for four, five and six visits. It branches on a pair of sources with an unmet distance requirement. Any successful extension has to ask about at least one disagreement of that pair. Disjoint unmet constraints give a lower bound on remaining questions. Supersets can be discarded when a smaller constraint remains. The program visits each candidate multiset at most once and compares the winning sets against the independent recipe. It directly tests all possible single flips of each winning twelve-question list and checks the quarter construction through distance twelve. The claim of exactly 35 at four visits is a finite Python result. The counterexample itself has a Lean proof.

## Unresolved

The sharp quarter price at larger distances leaves open the full set of optimal schedules there. A membership menu chosen before any replies and one adjusted as replies arrive are different models.
