# Before One

**Workshop 51 · Christopher D. Pang with Hearthline · 23 December 2026**

[Experiment](index.html) · [Lean proof](BeforeOne.lean) · [Replay](#replay) · [All experiments](../index.html)

> Humans learned to count on fingers, not primitives.
> — Chris Pang

A finger comes with an outline. How much of the work has that outline already done?

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/before-one/index.html` in a browser. Start with **Center only**, switch to **Both ends**, then check the extra question and switch back. In **One more question**, try 42 sites. The first six answers stay unchanged when you add a point at 16 to the one at 26. The last answer changes.

### What if every question is fixed in advance?

[Try the fixed lamps](fixed-lamps/index.html). With 42 sites, choosing only the last question after seeing the others saves a lamp. The two budgets tie at 35 sites. At 36, they part ways. [Proof and separate Mathlib replay](fixed-lamps/README.md).

## What do we bring to the table?

We supply possible sites, their equality, and a rule that counts each occupied site once. A world states which sites are occupied. It can be empty. The rule does not count repeated reports or resolve multiple objects at a single site. No geometry, order or distinguished origin is needed.

The question has two levels.

1. **What makes a given world contain exactly one occupied site?** Something is there, and no binary partition can exhibit occupied sites on both sides. For the converse, take a witness and cut at equality with it. Any different occupied site would refute the claim. This version takes decidable equality. A single partition can witness failure, but establishing occupancy on *both* sides can require two readings.
2. **What earns the right to say so?** At least one world must fit the evidence, and every fitting world must have exactly one occupied site. Merely having one slot on the page leaves the empty world possible. An inconsistent log earns nothing.

This is a bounded realization of the compatible-history discipline in [PAL's Author Choices](https://github.com/Grativy6/PAL-Lean-Audit/blob/main/papers/PAL/AuthorChoices.md). The frame and the source of a reading remain supplied. O04, O25 and D-FIRST-OCCURRENCE stay open. Nothing here creates the first distinction or derives the arithmetic numeral from no assumptions.

## Two different ways of looking

**Individual profiles.** Suppose a point carries all its test responses as a visible label. A nonempty world with no available split has just one visible label. Promoting that claim to one occupied site is uniformly sound exactly when distinct sites have distinct labels. A hidden copy coordinate can have any nonzero size. If the tests ignore it, every presence reading survives the duplication.

**Shared lamps.** Now each test gives one aggregate answer. It lights if *any* occupied site is in its region. The individual labels disappear. All subsets are initially possible, including the empty set. Readings are exact and refer to the same fixed world.

| Occupied sites | Lamp A covers left and center | Lamp B covers center and right | Extra lamp covers either end |
| --- | --- | --- | --- |
| Left | Yes | No | Yes |
| Center | Yes | Yes | No |
| Right | No | Yes | Yes |
| Left and right | Yes | Yes | Yes |

Each lone site has a distinct pair of readings. Yet five different worlds light both lamps. Even finding just one **single-site explanation** for both lights leaves four multi-site explanations alive.

## The exact receipt

For a consistent log, cross out every site covered by a NO. Exactly one occupied site is forced if and only if there is a YES and exactly one site remains.

Why? No occupied site can have been crossed out. Every YES therefore has a surviving witness. Switch on **all** surviving sites at once. Every YES still has its witness and every NO stays dark. That largest world fits. If a second site survived, it would already be a counterexample. And without a YES, the empty world fits.

For untrusted logs, give a candidate x, exhibit a YES, show that x alone matches every answer, and for each other y exhibit a dark lamp covering y. This also checks consistency. A fabricated YES on an empty region passes the simpler survivor count and fails this stronger test.

**Knowing how many versus knowing which.** With an external promise that exactly one of two mutually exclusive sites is occupied, the count can be certain while the location varies. With unrestricted presence tests, two fitting worlds always have a fitting union. So if one is forced, the name is forced as well. The difference lies in the allowed worlds.

## What it costs to ask

A fixed panel can certify every lone site precisely when each site has a nonempty set of lit questions and no site's set is contained in another's. Otherwise adding the smaller pattern to the larger changes nothing. This is an antichain condition on the columns. The Lean file proves the following small capacities by covering the columns with chains and exhibiting matching panels.

| Number of questions | Maximum sites with fixed questions | Maximum sites with adaptive questions |
| ---: | ---: | ---: |
| 2 | 2 | 2 |
| 3 | 3 | 4 |
| 4 | 6 | 8 |

For an arbitrary finite frame with n > 0 sites, the optimal worst-case number of deterministic yes/no presence questions is **1 + ⌈log₂ n⌉**. Any subset can be queried, at unit cost. The task asks only whether exactly one site is occupied. It allows zero or many. A strategy that stops early can pad the rest with ignored questions. An empty frame needs zero questions.

**Why the last bit cannot do double duty.** Suppose two different singleton worlds have followed the same answers up to the last question. Their union follows that same path. Its final answer is the OR of the two singleton answers, so it agrees with at least one. A detector accepting both singletons would accept their pair. Thus all the singleton paths must already be different before the last question. A depth of k + 1 supports at most 2^k sites.

**How to attain the bound.** Assign different k-bit addresses. Ask about the sites with each address bit set. If the replies are all dark, only address zero could be occupied. Ask whether anything exists at all. Otherwise at least one site exists. Ask whether anything lies *outside* the address read. A NO certifies exactly one. This works even when some addresses are unused. Only the last question depends on prior answers.

The bound concerns the worst case. Easy logs can settle earlier. It does not apply to a device allowed to ask directly how many things there are.

## Find it in Lean

[BeforeOne.lean](BeforeOne.lean) imports only Std. Names below are relative to BeforeOne.

| Question | Results |
| --- | --- |
| What is one? What does a view justify? | one_iff, profile_iff, promotion_iff, point_without_reading |
| Can extra copies hide? | hidden_copies, copies_many |
| When can the count vary separately from identity? | name_iff, either_side, fits_together, count_fixes_name |
| How can we check a log? | receipt_iff, earned_one_iff, consistency_iff, clear_floor_iff, broken_log |
| Can the panel certify all lone sites? | panel_iff, distinct_labels, counterfeit, Bench.two_bound, Bench.three_bound, Bench.four_bound, Bench.one_hot, Bench.six_panel |
| Why is the last answer needed? | Adaptive.collision, Adaptive.prefix_injective |
| What strategy wins? | Adaptive.plan_correct, Adaptive.depth_iff, Adaptive.capacity, Adaptive.threshold, Adaptive.empty_frame, Adaptive.forty_two_exact |

## Replay

With Lean 4.24.0 and Python 3.10 or newer, run these commands from the repository root. The script enters this workshop’s directory to pick up its pinned toolchain. No Mathlib download is needed.

```sh
sha256sum -c checkpoints/before-one.sources.sha256
sh examples/before-one/check.sh
```

To check just the proof, run `lean -DwarningAsError=true BeforeOne.lean` inside `examples/before-one`.

The full script builds into a temporary directory and uses Lean's own kernel replay over fresh imports. [Audit.lean](Audit.lean) checks all theorem dependencies, including generated lemmas. Only propext, Quot.sound and Classical.choice are permitted. The basic one_iff theorem uses none. The replay uses the same Lean kernel. The [record](Verification.txt) includes the separate [Python controls](controls.py), including an exhaustive search over possible next questions on boards through five sites. The HTML and Python are illustrations and checks. The Lean proof covers all finite sizes.
