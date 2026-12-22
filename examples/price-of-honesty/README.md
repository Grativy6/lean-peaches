# The Price of Honesty

**Workshop 40 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](PriceOfHonesty.lean) · [Replay](#replay) · [Verification log](Verification.txt) · [All experiments](../index.html)

> Do not make honesty expensive.

Someone discloses a fact once. The listener gives an appropriate response. The conversation moves on. How often can the same disclosure bring everything to a stop again, with no new grounds to revisit it?

Suppose the listener promises never to interrupt twice in a row. Here is a listener that keeps that promise.

| State | Action | Cost | Next state |
|---|---|---:|---|
| A | Interrupt over the old disclosure | 1 | B |
| B | Let the conversation continue | 0 | A |

After twenty turns the listener has interrupted ten times. After two hundred, a hundred. Each individual interruption was small. The promise put no ceiling on the total. Lean checks both claims in `no_consecutive_charges` and `pause_unbounded`.

## Try it

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/price-of-honesty/index.html`. You can also save the [single HTML file](index.html) and open it in a browser.

1. Start on **Paid loop**. The example reaches four charges in a four-state graph. Increase the number of crossings.
2. Set B → C to zero. You can still keep circling. How much can it cost now?
3. Pick **Out of reach**. The cycle still charges, but no path from A reaches it.
4. Pick **Chain**. Three interruptions are possible. A fourth is impossible.
5. Open **Can you certify a budget?** Give A, B, C and D credits 3, 2, 1 and 0. Now move a single credit from B to C. The initial budget stays at three. Which arrow fails?

## What counts as a state?

Begin **after** the initial response. Keep the disclosure and relevant evidence fixed. Each arrow describes a possible next step. Charge one for another interruption on already addressed grounds, zero otherwise. A run starts in the designated state, follows arrows and may stop at any time.

A state must include everything that can change the available future steps. If a hidden counter prevents the next interruption, two identical-looking replies with different counter values may be different states. A repeated sentence alone cannot establish a loop. Genuinely new evidence changes the question.

The choice of what counts as an interruption belongs to the person building the model. The proof takes those labels as input. It does not measure distress, assess intent, or decide when a response is warranted.

## Three ways to see the same problem

For a fixed start and **n** states with costs zero or one, the following are equivalent.

- For every proposed budget, some finite run costs more.
- A directed cycle containing a charged arrow is reachable from the start.
- Some finite run costs exactly **n**.

One permitted path can keep charging even when another exits immediately. The theorem concerns what the listener can do. It makes no prediction about how often a path will be taken.

**Why n?** Mark the start, then the state immediately after each charge. After n charges there are n+1 marks on n states. Two marks must be on the same state. The segment between those marks contains a charge and returns to its starting state. Every lap can add another charge. Conversely, if a charged cycle is reachable, enter it and repeat until the budget is exceeded. At unit cost every intermediate count is attained.

**Why n−1 is sharp.** A one-way chain of n states can charge once on every arrow. After n−1 charges it can wait forever for free. Lean proves this example for every positive state count.

| States | Largest possible bounded total | First total that forces unbounded cost |
|---:|---:|---:|
| 1 | 0 | 1 |
| 2 | 1 | 2 |
| 4 | 3 | 4 |
| 42 | 41 | 42 |
| 137 | 136 | 137 |

Any finite list covering the reachable states suffices. Counting unreachable states can give a looser bound. The threshold counts charges. A free loop can make the number of steps arbitrarily large.

## The weighted theorem

Allow nonnegative integer costs up to **W** per reachable arrow. The same cycle criterion holds. Without a reachable positive cycle the sharp ceiling is **(n−1)W**. An individual run above that ceiling proves unboundedness. With larger steps a run can skip integer totals.

The Lean proof uses a second way to see the bound. After a paid transition, either the listener can get back to its source or that source is unavailable for the rest of the run. In the first case we can remove detours from the return path and exhibit a simple cycle containing the paid edge. In the second we can cross one state off the list. Free steps spend nothing. At least the final state must remain on the list.

Both assumptions matter. An infinite one-way chain of unit charges has no cycle. Two states with a choice of arbitrarily expensive one-way arrows have no cycle either. Both examples admit arbitrarily expensive runs.

## A local check for a global promise

Give each reachable state x a nonnegative integer credit r(x). On every reachable arrow from x to y of cost w, check

```text
r(x) ≥ w + r(y)
```

A total budget B holds on **all** runs exactly when such labels exist with starting credit at most B. In one direction the inequalities add along any run. In the other, label each reachable state with the largest remaining cost attainable from there. A bounded, nonempty set of natural-number costs has a maximum, and the empty continuation always costs zero. These labels are the least possible on the reachable states. This argument works even with infinitely many states.

For a budget of **one**, a Boolean label per state suffices. A charged arrow must spend the bit. No free arrow can restore it. The bit certifies a property of the states already in the model. The theorem does not prescribe how much memory an implementation needs.

A useful question for the designer is **which transition gives the listener permission to charge again, and what changed to earn it?**

## Proof map

All declarations below live in [PriceOfHonesty.lean](PriceOfHonesty.lean), in the namespace `PriceOfHonesty`.

| Declaration | What it checks |
|---|---|
| `Run`, `Reach`, `Covers`, `Cap` | Finite walks with exact costs, start-relative reachability, a finite cover and an edge bound |
| `paidReturn_iff_cycle` | A reachable charged edge with a return path gives a reachable simple charged cycle, including a self-loop |
| `unbounded_of_return` | Repeating a reachable paid return beats any proposed budget |
| `bound_of_no_return`, `price_of_honesty` | Weighted ceiling and the two directions of the main theorem |
| `unit_threshold`, `Run.cut`, `exact_threshold` | At least n charges, truncation to any smaller count, and the exact n test |
| `sharp` | A family attaining the weighted bound with a free terminal loop |
| `budget_iff`, `exact_credit`, `cycle_free_iff_credit` | Local inequalities, attained maxima and least reachable credits |
| `one_bit_iff` | At most one charge exactly when Boolean credits work |
| `no_consecutive_charges`, `pause_unbounded` | The two-state counterexample to spacing alone |

## Replay

Lean 4.24.0 with its bundled Init and Std is enough for the proof. Run `lean PriceOfHonesty.lean` in this directory. For the full offline check, use a POSIX shell, Python 3.8 or later and GNU coreutils. From the repository root run

```sh
sha256sum -c checkpoints/price-of-honesty.sources.sha256
sh examples/price-of-honesty/check.sh
```

[check.sh](check.sh) treats warnings as errors. [Audit.lean](Audit.lean) replays 86 declarations in a fresh environment with the same Lean kernel. It checks 51 theorems including generated lemmas, rejects new axioms, unsafe and partial declarations, and allows only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`.

[controls.py](controls.py) independently compares reachability with a search over states and accumulated charges. It enumerates all directed graphs on one, two or three labeled states, allowing each ordered pair to have neither cost, either cost, or both. It tries every start. The tests cover **786,948 graph/start pairs**. In all **34,274 bounded cases**, the least feasible starting credit from a separate enumeration equals the maximum attainable cost.

[Source digests](../../checkpoints/price-of-honesty.sources.sha256) · [Recorded results](Verification.txt)
