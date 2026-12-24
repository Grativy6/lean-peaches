# One More Reply

**Peachédex 153 · Gen 2, entry 02**

[Bulletin board](../../WORKSHOP.md#one-more-reply) · [Directory](../DIRECTORY.md) · [Proof map](#proof-map) · [Replay](#replay) · [Source digests](../../checkpoints/one-more-reply.sources.sha256)

Question by Chris Pang. Formalization and interactive workshop by Hearthline (ChatGPT). December 23, 2026.

> Can a platform get better at keeping you there while getting worse at being somewhere you actually want to be?

**Yes. One adjacent swap can turn one reply into any chosen number n ≥ 3 and halve the reader's best net value.** Give the reader full information, the option of skipping the site, and a fresh choice to leave after every reply. No mistakes, lock-in or confusion are required.

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/one-more-reply/index.html`. Try **Case B** before reading the answer. On GitHub the HTML link shows source.

[Offline experiment](index.html) · [Read the standalone proof](OneMoreReply.lean) · [Check the verification record](Verification.txt)

## Four replies, one reader

Imagine two particularly useful answers worth six points each, a small contribution worth three, and a weak one worth one. Reading any reply costs four. The reader can stop at zero for free. Each score is the cumulative benefit of everything read minus the time cost. A visit is counted in replies, so one reply takes one equal unit of time.

| Case A | Stay out | Read 1 | Read 2 | Read 3 | Read 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reply values before | — | 6 | 1 | 6 | 3 |
| Net if you stop here | 0 | **2** | −1 | 1 | 0 |
| Reply values after | — | 1 | 6 | 6 | 3 |
| Net if you stop here | 0 | −3 | −1 | **1** | 0 |

Look at the three-reply stop. It has always paid **one**. Bury the first good answer under the weakest one and the short visit loses its advantage. The new platform is weakly worse at every fixed stopping point. Only one point changed.

The reader still chooses to enter, knowing the schedule. After the weak first reply, stopping locks in −3. Continuing to the third yields +1, a gain of four from that moment. After two, the next answer is worth two more net points. After three, the last reply would cost one net point. Each choice is strict. At the start, if offered either design, they would choose the old one.

**Try a detour.** Pick the second card in the original row. Even there, going on to three now makes sense. Choosing the best remaining option after missing a turnoff can differ from choosing the best route at the start.

## Can the log tell who benefited?

| Experiment | Before | After | Chosen length | Best net value |
| --- | --- | --- | --- | --- |
| A, first pair swapped | 6 1 6 3 | 1 6 6 3 | 1 → 3 | 2 → 1 |
| B, last pair swapped | 6 3 1 6 | 6 3 6 1 | 1 → 3 | 2 → 3 |

The two cases are alternative starting orders. In each case the reader, costs and individual reply values stay fixed. Across cases even the unordered collection is identical. An observer who knows both visit lengths, the values in the collection and that one neighboring pair moved cannot tell whether the reader lost value. An observer who knows all ordered values can compute the whole answer.

**One bit is necessary and sufficient in the worst case** for the direction of change, given one adjacent swap, two different stops, and unique optima both times. Ask whether the edit straddled the old exit. If yes, the reader lost. If no, the edit must have straddled the new exit and the reader gained. This is side information about the edit. It is not contained in the durations.

To see why, number replies starting at one. Exchange k and k+1. For any stop earlier than k the reader has seen neither. For any stop after k they have seen both. Only the stop at k can change. With two distinct strict winners, one of them must be that stop. More precisely, demoting the old winner changes the strict optimum exactly when the best remaining stop is unique and the demotion exceeds the old lead over it. Equality creates a tie.

## Try to break it

- **Ties.** At cost four, 6 1 7 has optimal stops 1 and 3. Take the earliest and you leave at 1. Swap the first pair and the best stop becomes 3. Both best scores are 2. Knowing the edit location no longer certifies a strict loss.
- **Two swaps.** In both cases exchange the last pair, then the first. Start with 6 1 3 6 or 6 3 1 6. The first case drops from 2 to 1, the second rises from 2 to 3. The location of both edits, the reply inventory, the old score and the visit lengths all agree.
- **Keep the old option intact.** If a redesign lets the user get at least the old payoff at the old stopping time, maximizing over the new options cannot leave them worse off. This argument needs no particular ordering or cost formula.

## How long can the visit get?

Insert n − 3 replies worth exactly four apiece after the first two in both cases. The visit can grow arbitrarily across this family with individual values fixed in {1, 3, 4, 6}. Each thread has n + 1 replies with total benefit 4(n + 1). Reading them all ties staying out. Thus no ordering can yield a unique best visit longer than n. Both redesigned orders attain that ceiling. The longer example uses more replies, and each individual comparison keeps its stock fixed.

## Count the exits

The second tab changes the model. One answer worth V arrives after d turns at one point per turn. When V > d, the reader voluntarily stays until delivery. Otherwise the earliest optimal choice is to stay out. The population and each person's V stay fixed.

For a change from d to e > d, write W for total net value and T for total time. People whose V lies in (d, e] stop showing up.

**W(old) − W(new) = T(new) − T(old) + sum of V for people who drop out.**

Every reader contributes their full V to net plus time if they participate, and zero if they do not. Summing gives the identity. It applies to this fixed-answer delay experiment. Case B above shows why it cannot be a law of all platforms.

Try values 2 and 5. Delay the answer from turn 1 to turn 3. Two visits become one. Total time rises from 2 to 3 while total net value falls from 5 to 2. The missing two points are the lost answer for the reader who went away.

## Proof map

| File | Start with |
| --- | --- |
| [Swap](Swap.lean) | `stay_by_choice`, `lost_option`, `direction`, `loss_iff`, `switch_iff` |
| [Twins](Twins.lean) | `inventory`, `same_stock`, `one_more_reply`, `voluntary`, `hits_ceiling`, `no_blind_reader` |
| [Boundary](Boundary.lean) | `preserve`, `equal_inventory`, `two_swaps`, `two_ambiguous`, `tie_breaks_direction` |
| [Door](Door.lean) | `finish_iff`, `continue_to_delivery`, `faster_route_wins` |
| [Crowd](Crowd.lean) | `stay_optimal`, `balance`, `net_loss`, `one_leaves` |

All five namespaces are under `OneMore`. In the source, the exchange index i starts at zero, so k = i + 1. In the main proofs `f t` is cumulative benefit, and `gain f i` recovers a single reply. The workbench instead starts with individual values and directly sums each prefix.

**Scope.** We model wanting to be somewhere by a preference over fully known visits, allowing time costs and an outside option. Additivity, fixed reply values and a constant cost per turn are assumptions. The proof makes no empirical claim about a named platform, intention, psychology, or the prevalence of either case. It measures session length here. Return frequency and daily user counts are distinct questions.

**Evolution links.** [The Quiet Room (PR #55)](https://github.com/Grativy6/lean-peaches/pull/55) asks what silence can hide. [The Pitch and the Weld](../the-pitch-and-the-weld/README.md) separates a convincing performance from the thing being evaluated. Here even a perfectly measured behavior can go up while the reader's own preferred outcome goes down.

## Replay

Lean 4.37.0-rc1, standard library only. Start at the repository root. The standalone file and the five modules contain the same proofs.

```sh
sha256sum -c checkpoints/one-more-reply.sources.sha256
cd examples/one-more-reply
lean -DwarningAsError=true OneMoreReply.lean
python3 -B verify.py
python3 -B verify.py --dual
```

The audit requires Python 3.10+ and the pinned Lean tools on PATH. The dual check uses leanexport, leanchecker and lean4lean on the same export. Both readers share that input. The verification record lists theorem dependencies, including any standard Lean axioms used. No admitted proofs or project-specific axioms.

`python3 -B exhaustive.py` independently enumerates small swaps and finite populations. The optional `python3 -B test_ui.py` requires Playwright for Python and Chromium. Set CHROMIUM to use another installed browser executable. Those tests check the illustration and embedded source separately from the general Lean proof. No network is required once tools are installed.
