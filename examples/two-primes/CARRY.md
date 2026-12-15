# The stop you almost left out

[**Try the switches**](waiting.html) · [Proof map](MAP.md) · [Six questions](carry.json) · [Earlier two-visit experiment](CHANGE.md)

[The distance behind 54](distance/README.md) · [Try Four threads](distance/index.html) · [What if a source leaves?](../remainders/ORIGINALS.md)

A courier started at 30 or 39. At the second visit they could have been at 30, 74, 85 or 106. A move costs its length. We want to know **where the courier started**, even when later visits are added.

These are the actual possibilities at signs +−+, Green then scheduled silence on the [three-prime board](RETURN.md). Now suppose we learn the third stop was 74.

| History through visit two | Cost so far | Further cost to 74 | Total |
|---|---:|---:|---:|
| 30 → 30 | 0 | 44 | 44 |
| 39 → 30 | 9 | 44 | 53 |
| 39 → 74 | 35 | 0 | 35 |

If the trip ends at visit two, the top two rows settle the question at every budget. At visit three, a budget of 44 admits **both starts**. The same two rows alone would falsely single out 30. The third row earns its place by being closer to a future stop.

[Lean checks](Carry.lean) that these three rows suffice for every common future described below. No list of fewer such rows can do that job. The eight original histories are retained in the source board.

## A test at one stop

A row holds the endpoint, the amount paid and the answer to the fixed question. Imagine removing one row. Can the remaining ones reach its endpoint within its paid cost?

- If a row with the same answer can get there, it can follow any future trip the removed row could take.
- If two different answers can get there, any such continuation already leaves the answer open.
- Otherwise, that endpoint at that budget witnesses a change. Removing the row loses a possible trip or creates false certainty.

This works because reaching a later destination directly costs at most the price of going by way of the removed stop. The [general theorem](../../CleanPeaches/Translation/Continuation.lean) assumes nonnegative integer travel prices, zero cost for staying put and the triangle inequality. It allows directed travel. All histories at one stop face the same future choices, and the question stays fixed.

The [reducer](../../CleanPeaches/Translation/Trim.lean) tries each removal against the rows that still remain. Removing two rows separately against the original list could let each rely on the other. Under positive cost between distinct stops, [every irredundant list has minimum row count](../../CleanPeaches/Translation/MinimumRows.lean). A short proof idea is to group rows by endpoint and paid cost. A necessary row has a local test for which it alone is affordable. A replacement in an equivalent list can be sent back through the original list. This round trip forces the same endpoint and cost. If two rows are necessary there, the replacement needs two answers there too. Summing the lower bounds gives the result.

The guarantee covers finding no match, one specific answer, or more than one answer at every total budget. The same tests survive additive unions of alternatives and any sequence of shared future visits. The size claim counts rows for that model. It excludes encoding length, counts, identities of all alternatives and permission to link observations. Restricting the possible future visits can make a smaller list sufficient.

## Two, three, four

Room B suggested keeping the number at **visit two** for +−−, Green then Quiet. The next schedule repeats the first one, then the second, with silence observed. There are sixteen starting histories.

| What the record must support | Minimum original rows | Additional witness |
|---|---:|---|
| Stop now | 2 | 2 → 2 and 29 → 32 |
| Also allow any one next request | 3 | 29 → 46 |
| Also allow two next requests | 4 | 29 → 18 |
| Allow arbitrary future destinations | 4 | Those four work indefinitely |

Seven on visit three leaves stops 50 and 72. At a total budget of 21, both 29 → 32 → 50 and 29 → 46 → 50 fit. For two Quiet visits, a different test emerges at 11. The route 29 → 18 → 18 → 18 fits, alongside 29 → 32 → 32 → 32. A three-row summary that passed every single next request now loses 18. [Staircase.lean](Staircase.lean) checks all the one-visit choices, the lower witnesses and the unrestricted four-row construction.

### What if the question changes?

Room A suggested asking for the **remainder modulo 7** of visit two instead. The four saved rows include 32 and 46. After Seven at a budget of 23 those are the two affordable labels in the reduced list. Both give 4 modulo 7. In the original list 29 → 51 → 50 costs 23, and 51 gives 2 modulo 7. The remainder is still open. The shortcut for the original question is correct. Reusing it for this coarser question loses the disagreement.

## How late can the first mistake be?

[Room B’s seven-stop example](delay.py) uses the signs −−− at 7, 11 and 19. At the original cap 108 both schedules agree.

| Green | Quiet |
|---|---|
| 10, 94 | 13, 40, 41, 52, 90 |

Start with Green, then Quiet. Keep asking about visit two. The two cheapest different answers are 13 and 90. At any total budget, their three-way decision agrees with the full board through **53 further switches**. Only a change from the previous request counts. The preceding request was Quiet.

At 54 switches the route through 40 costs 219. The one through 90 costs 220. The two-row record would settle on 13 at a budget of 219. Three rows, for 13, 40 and 90, suffice for every subsequent Green or Quiet word. The full list of candidates is a different question. It already includes 40 at budget 30 before any further visits.

### Same observation table, different waiting time

Use seven selected representatives indexed by $k=0,1,2,\ldots$ and put $m=30+1463k$.

| Green | Quiet |
|---|---|
| $10, 3m+4$ | $13, m+10, m+11, m+22, 3m$ |

Every position has moved by a multiple of $1463=7\cdot11\cdot19$. The original column counts, aligned counts, signs and the two request labels agree entry by entry across rosters. Travel still measures distances between the actual integers. Only these seven positions are admitted in the construction.

For $t$ further switches, the cheapest route starting its second visit at 13 costs $3+3t$. For $t>0$ the corresponding cost through $m+10$ is $2m-3+3t$. Through $3m$ it is the smaller of $4+4t$ and $3t+3m-9$. The two other stops never offer a cheaper competing answer. [Waiting.lean](Waiting.lean) derives the costs by induction over every later word. [Delay.lean](Delay.lean) compares the resulting decisions.

| $k$ | First failing number of switches | Budget showing a false unique answer |
|---:|---:|---:|
| 0 | 54 | 219 |
| 1 | 2,980 | 11,923 |
| 2 | 5,906 | 23,627 |
| any $k$ | $54+2926k$ | $219+11704k$ |

[The lift theorem](Lift.lean) makes the quantifiers explicit. For any proposed test length, some roster with this same observation table passes every shorter test of the two-row shortcut and fails later. A bound which also uses the geometry has more information to work with.

## Replay

Use Python 3.10+ at the repository root. The last command needs the [Mathlib-only environment](README.md#replay).

~~~sh
python3 -B examples/two-primes/carry_check.py
python3 -B examples/two-primes/delay.py
python3 -B examples/two-primes/replay.py
~~~

The [direct checker](carry_check.py) groups all 866 original histories into 39 observations and compares at every represented endpoint. The unrestricted totals are 149 retained rows for the earlier source, 147 for the second and 167 for the ordered pair. These are computations over the finite board. The underlying minimum theorem is general. The checker also tries every smaller starting list for the three finite horizons above. The [independent cost calculation](delay.py) checks all words through length nine on three rosters and follows each alternating example up to its first failure.

For a fresh process, set `CLEAN` to your [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches) checkout. The first command compares the starting possibilities at 74. In the second, the field called `now` is frozen at visit two even when visit three is supplied. The selected ID locates an observation, leaving all histories matching it available.

~~~sh
python3 -B examples/two-primes/change.py --board | python3 -B "$CLEAN/carry.py" - then --end now --spent move --by first --by second --case d30-d30 --visit 74 --budget 44 --show
python3 -B examples/two-primes/change.py --board | python3 -B "$CLEAN/carry.py" - now --end now --spent move --by first --by second --case d29-d46 --visit 50,72 --budget 21 --show
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/two-primes/carry.json --shelf carry.stop carry.future carry.minimum carry.stairs carry.wait carry.delay
~~~

## Open

Which original histories remain necessary if future visits can only ask a named set of questions? Can a receiver verify the smaller record without trusting whoever chose those questions?
