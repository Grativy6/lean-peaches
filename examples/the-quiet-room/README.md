# The Quiet Room

**Workshop 52 · Christopher D. Pang with Hearthline · 23 December 2026**

[Experiment](index.html) · [Room](TheQuietRoom.lean) · [Earn two](EarnTwo.lean) · [Two voices](TwoVoices.lean) · [Replay](#replay) · [All experiments](../index.html)

> Nobody spoke. What would let you tell whether anyone was afraid to?

Open `examples/the-quiet-room/index.html` offline in a checkout of this repository. Start with **One voice**, then try **Nobody**. The public record stays the same. In **Private tally**, change the error limit from one to two. In **Earn two**, add a third site and ask which cards separate A from B.

## What can a quiet room tell us?

Fix a nonempty group, one issue and one occasion. Give “peaceful” the narrow meaning “nobody is afraid to speak about this issue.” Disagreement is allowed. The opposite extreme is universal fear. There can be rooms in between.

One room has no fear and nothing to raise. Another has everyone wanting to speak and everyone afraid. The public record in both is silence. Listening for longer gives no guarantee of a distinction. There are even histories where both rooms remain quiet on every occasion.

**The exact test.** A perfect two-way decision rule exists if and only if the two sets of possible records are disjoint. A shared record would require two answers from the same input. If there is no shared record, membership in the second set suffices. This is a classical existence proof for arbitrary sets. The tally below has an executable rule.

For one particular record, keep each explanation that can produce it. If both survive, leave the question open. If neither survives, recheck the assumptions. A new signal only needs to separate explanations that shared the old record. Any deterministic summary of the old record keeps its collisions.

**What if fear can silence the test?** Suppose some signals are protected, all others can be erased together or separately, and no signals can be added. Every pair of ideal records from opposite cases must differ somewhere protected. That condition suffices as well. Otherwise erase all optional signals on each side. The remaining records coincide. Different pairs may rely on different signals.

See [TheQuietRoom.lean](TheQuietRoom.lean) · `decision_iff`, `extra_signal_iff`, `shared_survives`, `Erasure.protection_iff`.

## A second chance to speak

Suppose public speech requires both willingness and absence of fear. Give everyone another opportunity in which the effect of fear alone is removed. W denotes the people who speak then. If everyone was silent in public, the exact set of possible fear profiles consists of **all supersets of W**. The smallest is W itself. The largest is the entire room.

| Evidence after silence | If everyone must feel alike | If people may differ |
| --- | --- | --- |
| Nobody speaks | Both extremes fit | Every profile fits |
| Some but not all speak | Everybody was afraid | Each returning speaker was afraid. Every silent person is unresolved. |
| Everybody speaks | Everybody was afraid | Everybody was afraid |

A single returning voice rules out the fear-free room. Silence at both opportunities never certifies a fear-free room in this model. The result depends on keeping willingness fixed. A change of topic can produce the very same new voice in a room with no fear at all. Nothing in the model verifies that a real intervention removes pressure or preserves willingness.

See `quiet_iff`, `endpoint_promise_iff`, `everyone_iff`, `cannot_clear`, `changed_topic`.

## A separate experiment with anonymous slips

Use one slot per person. Let y report fear, s report no fear, and u pass. Put n = y + s + u. Assume an independently justified upper bound e on mistakes among the submitted answers. Either state is possible for each pass. No independence or sampling assumption is needed.

The true number afraid can be **every integer** in this interval.

```
max(0, y − e)  ≤  k  ≤  n − max(0, s − e)
```

Start at k = y. To go lower, mark enough fear answers mistaken. To go higher, fill passes with fearful people first, then use mistaken no-fear answers. The bounds are sharp.

- A mixed room is forced exactly when y > e and s > e. Each side keeps a witness even if all the errors fall there.
- An exact headcount of two afraid is forced exactly when y = 2, u = 0 and e = 0.
- With an independent guarantee of unanimity, r actual answers guarantee the right decision on every permitted tally exactly when r > 2e. Report universal fear if y > e. At or below the threshold, y = max(0, r − e) is possible at either extreme. This is a worst-case guarantee. A particular smaller tally may still settle the question.
- With one possible mistake, a tie with one reply each way fits both extremes. Three answers suffice under the promise. Two answers each way disprove that promise under the same error bound.

See `QuietRoom.Tally.range_iff`, `mixed_forced`, `threshold`, `shared_tally`, `TwoVoices.exactly_two_afraid`.

## How do we earn two?

[Before One](../before-one/BeforeOne.lean) supplies a frame of sites, a notion of equality and occupancy. A site counts once. The structural test uses decidable site equality and access to every binary division. A populated split has witnesses on both sides.

**One** means there is something present and no populated split.

**Two** means there is a populated split and no split of the splits.

To see what the second line counts, record each split by the pairs of occupied sites it separates. This removes left and right labels and ignores empty sites. The proof identifies this representation exactly with the rule that two divisions agree up to a flip on occupied sites.

```lean
theorem two_iff_one_cut [DecidableEq X] (w : World X) :
    Two w ↔ One (Cuts w)
```

With two occupied sites every populated split separates them. Conversely, take a populated split. If either side held distinct sites, isolating one of them would separate a pair the first split kept together. That would be a second split. Each side must therefore contain exactly one. The final step applies the old test for one to the separation records themselves, using classical equality on those records.

With three sites the cards are A | BC, AB | C and AC | B. “Does this card separate A and B?” splits the cards into yes, no and yes. The attempt to claim two fails.

**Limited measurements.** Suppose every subset of the frame starts possible and each lamp gives an exact YES when some occupied site lies in its region. A consistent record forces two exactly when the NO readings leave two sites and each has a YES that only it can explain among those survivors. A single YES covering both leaves open a world with just one. The proof removes any site without an isolating YES from the largest fitting world.

See [EarnTwo.lean](EarnTwo.lean) · `two_iff_halves`, `two_iff_cut`, `same_iff_apart`, `two_iff_one_cut`, `two_iff_unsplit`, `forced_iff`, `earned_two_iff`.

## One cut in six chairs

Count the actual states represented, with a witness required for each. Two afraid replies, two unafraid replies, two passes, at most one mistake. The headcount of fearful people can be 1, 2, 3, 4 or 5. Every compatible room still contains both states. There is exactly one populated split of the represented states.

One protected speaker out of two publicly silent people is consistent with one state or both. Having two explanations for a record is a different claim from having two states in the room.

See [TwoVoices.lean](TwoVoices.lean) · `same_return`, `earn_both`, `six_chairs`, `one_cut_tally`.

## Replay

With Lean 4.24.0 and Python 3 available, run these commands from the repository root. The script reuses the exact copy of [BeforeOne.lean](../before-one/BeforeOne.lean) from Workshop 51.

```sh
sha256sum -c checkpoints/the-quiet-room.sources.sha256
sh examples/the-quiet-room/check.sh
```

This compiles the four modules in a temporary directory with warnings treated as errors. [Audit.lean](Audit.lean) replays their declarations against fresh Init and Std imports using Lean's kernel, rejects new axioms, unsafe and partial declarations, and checks the theorem dependencies against propext, Classical.choice and Quot.sound. No Mathlib dependency. [TheQuietRoom.lean](TheQuietRoom.lean) also runs on its own with `lean TheQuietRoom.lean` inside `examples/the-quiet-room`.

The three new modules contain 52 named theorem statements. [Verification.txt](Verification.txt) includes the earlier Before One module and generated lemmas in the replay totals. [controls.py](controls.py) independently enumerates small cases. The HTML illustrates the rules and runs offline. The Lean proofs concern the stated models.
