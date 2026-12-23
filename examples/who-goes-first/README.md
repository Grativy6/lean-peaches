# Who Goes First?

**Workshop 44 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](WhoGoesFirst.lean) · [Replay](#recheck-the-work) · [All experiments](../index.html)

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/who-goes-first/index.html`. Start with **Overlay → Keep the summary**. Then try **Six orders → Swap the first two** and **Middle step → Drop and restore**. Every button works locally.

## What did the typo add?

> What would my AI think of me if it *was* all my posts?

The intended wording was *read* (R). The post said *was* (W). An automatic paraphrase suggested *was trained on* (T). The ensuing request asked for both the range of the posts and an extrapolation about a personal AI with layers. There is one actual reply. Neither R nor T has a separate observed answer.

One reading of the 17 sentences puts the turn at sentence eight, when the reply imagines a personal AI holding the archive. The first seven describe the feed. The next ten give the summary a second use.

| What the summary picked out | What the imagined AI could do with it |
| --- | --- |
| A critique tracing sources | Follow a citation trail |
| Experience making things | Test whether a plan could be built |
| Questions left unresolved | Preserve uncertainty in a later conversation |

The same material supports both readings. That is evidence for a layered structure *inside the reply*. How much the typo contributed remains a separate question. All ten later sentences could also answer the explicit follow-up.

For the experiment I marked five features present in W. The first two describe the range and the tensions in the feed. The last three concern keeping events in sequence, using different slices for different questions, and holding conflicting views open. This rubric was chosen after reading the answer. The five equally weighted features are a way to measure one interpretation. They cannot measure all meaning or establish the user's intent.

## The transparent layer

Treat a reply as the set of features it contains on a fixed, finite list. A transparent overlay preserves every feature in the base. **Shared intent alone does not imply this.** Preservation is a testable extra assumption once both profiles are available.

For any two profiles, additions plus the initial size equal the final size plus drops. If the count grows by two, three additions and one loss could explain it. Net growth equals all additions exactly when the base survives. See `Layers.balance` and `Layers.overlay_iff`.

Let K be the common core. Assume K ⊆ R ⊆ W and allow all profiles between the bounds. On distinct features, every integer from zero to |W ∖ K| is attainable. With two shared summary items, there are eight possible R profiles and **0, 1, 2 or 3** additions. Even a zero count leaves room for a different emphasis or phrasing.

More generally, if L ⊆ R ⊆ H ⊆ W, the exact interval is [|W ∖ H|, |W ∖ L|]. Under these assumptions it collapses precisely when L and H agree on all scored features. Additional correlations can fix the count without fixing the profile. For instance, exactly one of two features could be present. See `exact_range`, `interval` and `count_known_iff` in `WhoGoesFirst.Layers`.

## What if we ask R second?

Call that later answer D. Hold the same follow-up fixed. Keep K ⊆ R ⊆ W. Each row below assumes the indicated constraint is consistent with the evidence and allows every R meeting it.

| How prior conversation may affect R | Exact range of W additions over fresh R |
| --- | --- |
| Anything | 0 through size(W ∖ K) |
| Only add, so R ⊆ D | size(W ∖ D) through size(W ∖ K) |
| Only remove, so D ⊆ R | 0 through size(W ∖ (D ∪ K)) |
| No change | Exactly size(W ∖ D) |

For example, imagine that D shows the first four features. Under addition only, the missing fifth item was absent in fresh R, so W added between one and three. Under removal only, the first four must already have been present, so W added zero or one. Stability pins it at one. See `late_can_only_add` and `late_can_only_remove`.

## Which assumption is weakest?

A rule permits pairs of fresh and later answers for the **same wording**. A weaker rule permits more pairs. To resolve an observed answer there must be at least one possible fresh answer and they must all agree.

* With at least two labels there is no single weakest identifying rule in general. Two incompatible rules can each name a different unique answer. Fix a proposed fresh answer and the weakest rule forcing it excludes precisely its competitors in the observed column.
* Allow every unchanged pair as a possibility. For a particular observation y, the weakest resolving rule now forbids only changes into y from another answer. To decode a later absence, forbid loss. To decode a later presence, forbid gain. To guarantee decoding for either outcome, require stability.
* Seeing W alone leaves all four pairs of fresh R and T bits possible, even if each wording would be stable on repetition. A rule about the same wording supplies no comparison across wordings.

See `requested_answer`, `no_weakest`, `weakest_with_anchor`, `resolves_iff`, `all_answers_iff`, `all_decoders` and `was_only`.

## Two meanings of order

**Asking in a different order** can change the replies. Model an exact reset to the same state with fixed randomness. Give each nonempty ordered prefix without repeats its own answer bit. There are 3 first positions, 6 ordered pairs and 6 full orders, hence 15 bits and 32,768 possible tables. The six runs are RTW, RWT, TRW, TWR, WRT and WTR. These counts describe possibilities and carry no probability weights.

A single row always admits a stable explanation. Under arbitrary change or either one-sided rule, recovering all three fresh answers in every case requires and suffices to start a run with each wording. With stability assumed, one full run suffices. To determine in every case whether all final answers are invariant under swapping the earlier two, or whether every answer agrees with its fresh value, all six orders are required under the first three rules. An observed disagreement can settle a particular case sooner.

The witness in `example_read_last` gives every first and second answer zero. Only WTR ends in one. TWR ends in zero. All pair tests miss the effect. See also `one_run_iff`, `fresh_plan_iff`, `stable_plan_iff`, `swaps_iff` and `stability_iff`.

**Comparing fixed replies in a different order** can change how many additions are counted. The sum along A → B → C equals the direct additions from A to C plus one for every item that goes 010 or 101. If C preserves A, the two counts agree exactly when A ⊆ B ⊆ C. See `through_middle` and `exact_chain`.

## Recheck the work

The standalone source uses Lean 4.24.0 and Std. With that Lean version and Python 3.8 or later on the path, run these commands from the repository root.

```sh
sha256sum -c checkpoints/who-goes-first.sources.sha256
sh examples/who-goes-first/check.sh
python3 -B examples/who-goes-first/controls.py --details
```

The final command is optional. It prints the candidate fresh triples for each observed row and rule. The [check script](check.sh) compiles in a temporary directory with warnings treated as errors, replays the declarations with the same Lean kernel over fresh Init and Std imports, checks axiom dependencies, then runs separate Python enumeration. See [Verification.txt](Verification.txt) for the recorded run. The 42 public theorem statements are counted separately from the private helper and generated lemmas.

The [Python checks](controls.py) include all 64 choices of runs, every binary relation on two and three answer labels, and finite profile tests. The interactive page is a separate implementation of the examples. No live model was queried or reset. A fresh trial with different randomness would supply another observation without recovering the original unasked reply.
