# The Cost of Remembering

**Workshop 41 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](TheCostOfRemembering.lean) · [Replay](#replay) · [Verification log](Verification.txt) · [All experiments](../index.html)

> “I remember charging once.”  
> “Was it for A?”

A listener charges once for each new disclosure and lets every repeat go by. A charge could be an interruption that costs the speaker a turn. Two conversations have each cost one turn. Now A comes up in both.

| What came before | Charges so far | Next ID | Required answer |
|---|---:|---|---|
| A | 1 | A | Decline |
| B | 1 | A | Charge |

The count is right in both conversations. The listener still needs to know **which** disclosure came up.

## Try it

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/cost-of-remembering/index.html` in a browser. No installation or connection is needed to play.

1. Start with A on the left and B on the right. Offer C next. Both sides agree. Is that enough to let them share a memory state?
2. Offer A instead. A single follow-up forces different answers.
3. Change the two sets until no follow-up can tell them apart. How many choices of the next ID did you need to rule out?
4. Add one more possible ID. The number of possible sets doubles. The number of bits increases by one.

## Three promises

Fix an episode with *n* possible IDs. Any ID can recur immediately or after arbitrarily many other offers. No resets occur. The listener is deterministic. At each step it sees the current ID and its retained state, decides whether to charge, and updates its state. Each input is already an eligible offer. Deciding when an interruption is warranted and recognizing two descriptions as the same ID are outside the model.

| What must the listener do? | Minimum states | Minimum bits |
|---|---:|---:|
| Never charge the same ID twice | 1 | 0 |
| Also make at least one charge possible somewhere, for *n* ≥ 1 | 2 | 1 |
| Charge every ID on its first offer and decline every repeat | 2ⁿ | *n* |

**Why zero?** A listener that always declines keeps the first promise. It has just one possible state.

**Why one?** Suppose a charge leaves the state unchanged. Offer the same ID again immediately. The listener sees exactly what it saw before and charges twice. So a listener that can ever charge needs at least two states. Two suffice. Spend one shared allowance on the first offer, then decline everything, even a new ID. That last choice explains why the second promise is weaker than the third.

**Why one bit per ID?** Every subset of IDs can occur as the set already seen. Take two different subsets. Some ID belongs to exactly one of them. Offer that ID next. The two required answers differ, so those histories must lead to different states. All 2ⁿ subsets need distinct states. For the matching construction, start with *n* clear bits. On each offer, charge if its bit is clear, then set it. The [Lean file](TheCostOfRemembering.lean) implements this listener with bit operations and proves it works for every finite history.

## Who keeps the memory?

[The Price of Honesty](../price-of-honesty/README.md#proof-map) asked whether a given graph of possible interactions stays within a budget. Its `one_bit_iff` theorem labels existing states with a Boolean credit to certify a one-charge budget. Here we ask how many distinct states a listener needs to choose the correct next action.

Suppose a view of history arrives with every offer. **Zero extra private bits suffice for the third promise exactly when equal views guarantee identical sets of seen IDs.** Otherwise the same view and the same next ID could demand opposite answers. Conversely, when all histories behind a view agree, membership for each ID has an unambiguous answer.

A running count fails that test. A checklist passes. The checklist can forget the wording, the order and how many times each ID appeared. It still holds information, and the storage cost of providing that view is outside the listener's private budget.

## Proof map

All names below are in `TheCostOfRemembering`.

| Lean declaration | What it checks |
|---|---|
| `silence_suffices`, `one_state_iff_silent` | In a one-state listener, preventing a second charge forces silence. |
| `a_charge_changes_state`, `nontrivial_iff` | For a nonempty ID type, two states are necessary and sufficient to allow some charge while preventing repeats. |
| `FirstOnly.safe` | The exact first-offer rule prevents repeat charges after any gap. |
| `same_state_same_seen`, `count_alone_fails` | A single membership query separates the two singleton histories. |
| `recorded`, `distinct_histories` | Every subset is realized, and different subsets lead to different states. |
| `remember`, `remembered`, `remember_works` | The bit mask records membership and implements the exact rule. |
| `states_iff`, `bits_iff`, `one_disclosure` | The sharp bounds include zero IDs and the one-ID case. |
| `no_private_memory_iff` | A supplied view determines every answer precisely when it separates different seen sets. |

The finite counting argument adapts the pigeonhole proof in [Closing Time](../closing-time/ClosingTime.lean).

## Replay

Use Lean 4.24.0 with its bundled libraries, Python 3 and a POSIX shell. From the repository root run

```sh
sha256sum -c checkpoints/cost-of-remembering.sources.sha256
sh examples/cost-of-remembering/check.sh
```

The [script](check.sh) compiles with warnings treated as errors. [Audit.lean](Audit.lean) replays 68 declarations in a fresh environment over Init and Std. It rejects unsafe or partial declarations, new axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [recorded run](Verification.txt) checks 42 theorems including generated lemmas.

The independent [Python checks](controls.py) enumerate 47,150 labelled tables with one or two IDs and one to three states. The start state is fixed at zero. A table with *m* states and *n* IDs has *mn* entries, each with *m* possible next states and two possible actions. Unreachable states are included.

For each table, the checker follows every reachable triple of listener state, IDs offered and IDs charged. Each ID is unseen, seen but unpaid, or charged. At most *m* × 3ⁿ triples suffice to cover every finite history. For two IDs, none of the 46,656 three-state tables satisfy the exact rule. A separate construction check covers bit masks for zero through eight IDs, including the four-state listener for two IDs. Lean proves the bounds for arbitrary *n*.
