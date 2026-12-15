# When can you name both visits?

[Open the experiment](change.html) · [Source map](MAP.md) · [Six questions](change.json)

At a maximum move of 18, **no possible observation identifies the whole trip**. At 21, two observations do. Allowing more histories can make a previously impossible observation possible.

Select **The gap** and then **Return at 21**. Leave all three sheets free to change. The signs +−− with Green followed by Seven first become possible at 21. Only 29 → 50 fits. To see the next alternative, move the limit to 43.

## What is visible

Use the [two scheduled visits](RETURN.md#the-porch-changed-the-second-visit) at limit 108. At each visit the source is a positive integer coprime to 7, 11 and 19. Keep the same three square signs. The observer sees those signs, the first request and the second request. Each request can be Green, Seven or **observed silence**. The first and second schedules differ.

Let $i$ be the earlier source and $j$ the current one. Admit a history if $|i-j|\le b$. This is a model of change between the actual integers on our sheets. Labels for people or records need their own relation. The bound and the ability to link visits are assumptions.

## One observation, three questions

The new observation above leaves $i\in\{2,29\}$ and $j\in\{50,72\}$. Here are all four histories.

| Earlier → current | Move | What this adds |
|---|---:|---|
| 29 → 50 | 21 | The first matching history |
| 29 → 72 | 43 | A second possible ending |
| 2 → 50 | 48 | A second possible start |
| 2 → 72 | 70 | A fourth history with no new endpoint |

At 20 this record contradicts the declared assumptions. At 21 through 42 both visits are forced. At 43 through 47 we can still say where the trip started. A question about the current source is open. From 48 on, both endpoints are open.

**The sharp result across all patterns** is an existence statement. Does *any* possible observation at this allowance answer the chosen question uniquely?

| Question | All nonnegative integer limits that work |
|---|---|
| What was the earlier source? | 0 through 47 |
| What is the current source? | 0 through 42 |
| What is the ordered pair? | 0 through 17 and 21 through 42 |

[Limits.lean](Limits.lean) and [Gap.lean](Gap.lean) check all eight sign triples and nine possible pairs of requests, including impossible combinations. For example, 30 → 30, 87 → 96 and 83 → 96 witness ranges of whole-trip identification at 0–8, 9–13 and 13–17. The last witness admits a competitor at 18. Nothing else is unique until the two new patterns at 21. Once two histories disagree at a **fixed** observation, increasing the allowance cannot remove that disagreement.

## Six again

At rest, six patterns give a single current value. Here is where each of those observations first admits a different value.

| At rest | First different start | First different ending | Competing history for that ending |
|---:|---:|---:|---|
| 2 | 3 | 3 | 29 → 32 |
| 8 | 3 | 3 | 32 → 29 |
| 29 | 6 | 6 | 2 → 8 |
| 30 | 9 | 35 | 39 → 74 |
| 39 | 9 | 4 | 39 → 43 |
| 43 | 31 | 4 | 74 → 39 |

Moving by one leaves every old candidate list for the current source unchanged. Four newly possible observations identify 50 → 51, 51 → 50, 61 → 62 and 62 → 61. Moving by six gives six unique current answers again. **Only the original result at 30 survived.** The five new exact answers come from other patterns. These counts are over distinct observations. Several histories can lead to one observation.

## Which sheets changed?

At a prime $p\equiv3\pmod4$ in this experiment, identical original rows imply $i\equiv\pm j\pmod p$. Opposite nonzero residues have opposite square signs. Because the signs stayed the same, a sheet is unchanged exactly when its prime divides the move. [Proof](Preserved.lean)

If at most one sheet changes, at least two of the primes divide the distance. The three products are 77, 133 and 209. With sources at most 108 the only nonzero possible distance is **77**. Direct counts find 22 such ordered histories.

With any requirement to preserve at least one sheet, the two Green requests with signs +−+ still force 39 → 39, however large the movement allowance is. The four candidate costs are 9, 13, 0 and 4, and only zero is divisible by one of the primes. [The combined theorem](Preserved.lean) shows that the gap in the whole-trip row occurs only when all three sheets may change.

Room B found a sharp test of cost accounting. For signs +−− and Green twice there are just two ways to end at 8. One costs 6 and changes three sheets. The other costs 21 and changes two. Limits of 6 and 2 admit **neither** alternative. The current source remains 29. [Direct Lean check](ChangingAnswers.lean)

## What a small receipt can keep

For one fixed observation, one requested answer and one cost, retain a cheapest history. Retain a cheapest history giving a **different answer** if one exists. These two histories suffice for every later allowance. They tell the receiver when any history fits, which value is forced while there is just one, and when a disagreement appears. If both costs are equal, ambiguity begins immediately. An empty list supports no answer.

The [general lemma](../../CleanPeaches/Translation/FirstDifferent.lean) also proves that rooms can combine these small lists and reduce again without losing those decisions. For additional costs, group by the tuple of other prices and apply the same construction within each group. Any later test of those other prices works. This keeps at most two witnesses per group. It need not be the smallest possible representation.

The receipt cannot promise the full set of alternatives or the number of histories. At 30 the witnesses for the current source can omit 39 → 30. Reusing just those witnesses to ask about the *earlier* source at limit nine would give a wrong answer. [The checked counterexample](ChangingAnswers.lean) is named `changed_question`.

## Replay

The independent [dot count](change.py) uses the original columns for its second price and checks the divisibility shortcut for every one of the 866 pairs with the same signs. The Lean runner uses the [pinned Mathlib setup](README.md#replay). From the repository root run

~~~sh
python3 -B examples/two-primes/change.py
python3 -B examples/two-primes/replay.py
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/two-primes/change.json --shelf change.gap change.current change.past change.77 change.one change.keep
~~~

With the [CLEAN checkout](https://github.com/Grativy6/clean-peaches) in `CLEAN`, inspect the actual competing pair. Each state of this board is already a complete ordered history. Select an observation with the state ID. Nothing assumes that the two numbers match.

~~~sh
python3 -B examples/two-primes/change.py --board | python3 -B "$CLEAN/changes.py" - now --by first --by second --case d29-d29 --limit move=6 --limit sheets=2 --show
~~~

## Open

When a third visit is added, a route can be needed because of where it can go next. How far can we compress a partial route if later visits may still have to join it?
