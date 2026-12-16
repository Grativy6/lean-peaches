# Who was paired with two?

[The six reports](README.md) · [Try them](index.html) · [Pascal’s row 210](PASCAL.md) · [Seven questions](pairing.json) · [Proof map](../MAP.md)

A report can use either of two teams. A team works only if both of its suppliers remain available. Give four suppliers the prime labels 2, 3, 5 and 7.

| Arrangement | Teams | Team products | Product of both | Gcd of both | Lose 2 and 3 |
|---|---|---|---:|---:|---|
| I | 2 with 3, 5 with 7 | 6 and 35 | 210 | 1 | Survives via 35 |
| II | 2 with 5, 3 with 7 | 10 and 21 | 210 | 1 | Blocked |
| III | 2 with 7, 3 with 5 | 14 and 15 | 210 | 1 | Blocked |

Every arrangement gets through after **any one** withdrawal. If 2 and 3 are missing and the report is blocked, try 2 and 5. Only II survives this second test. The second test starts from the original arrangement each time.

Each prime names one supplier. The product of the badges on one team determines the set of suppliers exactly. A team works after a withdrawal precisely when its product and the product of the missing badges have gcd 1. Multiplying the alternatives together loses their grouping. [PrimeRoutes.lean](PrimeRoutes.lean) proves the encoding and gives the first two arrangements as a control.

## Why the exchange works

Suppose the teams in one arrangement are nonempty and disjoint, with any number of suppliers on each. A smallest loss that blocks the report takes one name from each team. Given such a loss, put a name back and try a replacement. All the other teams are already blocked. The replacement blocks this team exactly when it belongs to it.

For any two distinct such arrangements, the first possible difference in survival occurs at **the smaller team count**. Smaller losses leave at least one team in each arrangement working. If the counts differ, a smallest loss blocking the arrangement with fewer teams leaves the other alive. If they agree, try a smallest blocking set in one. If it blocks both and all single replacements get the same answers, the exchange rule recovers identical teams, a contradiction.

[RoutePrice.threshold](RoutePrice.lean) compares entire tables of yes/no answers through a loss size. It does not count how many questions it takes to *find* the right loss. Overlap breaks the exchange rule. A single shared supplier could silence many teams.

## Overlapping and alternative routes

A report can have several routes. Losing one required supplier closes a route. It takes the loss of every route to silence a report. No routes means the report never runs. One empty route means this report needs no suppliers.

For each proposed remainder, gather the routes of the reports that disagree with it. A loss blocks that objection if it hits all those routes. The impossible remainder 1 modulo 1 also checks whether there are any reports at all. [The finite arithmetic test](PROOF.md#which-loss-can-change-a-verdict) covers every positive modulus.

**All loss sizes.** Keep at least one dissenting report supplying each inclusion-minimal route. If a larger route can run, a smaller route inside it can run too. Conversely, suppose a minimal route is missing. From every minimal selected route, take one supplier outside that missing route. Removing these names blocks the entire selection’s dissent and preserves the missing route. [RouteBounds.lean](RouteBounds.lean) gives the exact criterion and an upper bound on the size of a revealing loss.

**Bounded loss.** For each minimal route you want to keep alive, exclude its suppliers from consideration. To block the selected dissent, every still-working selected route requires at least one loss among its remaining names. An empty requirement here makes blocking impossible. Any set of disjoint requirements needs at least that many additional losses. [RouteSearch.lean](RouteSearch.lean)

**One fixed route per report.** The exact set of surviving identities supplies a way to continue. Reaching the same set with fewer losses leaves at least as much budget for any later steps. This can greatly reduce repeated work. The identity set alone can lose this property if a surviving report has several fallback routes. [LiveSets.lean](LiveSets.lean)

[Readable.transfers and Readable.shared_loss](Readable.lean) separate faithful preservation from continued availability. Zero surviving reports on each side is a correct comparison. An assertion that at least one survives every permitted loss needs its own proof.

## Why a minimum can have a short explanation

Each failure identifies a specific withdrawal, a proposed remainder and a nonempty set of original reports that still contradict it. Every sufficient selection must include at least one report from this set. Collect necessary sets from any of the declared source histories. If a smallest selection meeting these requirements passes the complete comparison, no smaller selection can work. Another failure supplies a new requirement, so the same candidate cannot repeat.

[RouteChoice.lean](RouteChoice.lean) proves this argument. A short list of requirements can certify a lower bound without establishing that a selection passes. The latter needs a separate check. The implementation is ordinary Python, checked against independent enumerations.

## Try it

From the repository root, use Python 3.10 or newer.

~~~sh
python3 -B examples/remainders/routes/pairing.py
python3 -B examples/remainders/routes/check.py
python3 -B examples/remainders/routes/pascal.py
~~~

With `CLEAN` set to the companion checkout containing `routes.py`, try a fixed zero and three reports saying 1, one per arrangement.

~~~sh
python3 -B examples/remainders/routes/pairing.py --example | python3 -B "$CLEAN/routes.py" - --loss 1
python3 -B examples/remainders/routes/pairing.py --example | python3 -B "$CLEAN/routes.py" - --loss 2 --show
~~~

With one loss the reference and any one report suffice. With two, the reference and all three reports are necessary. No test supplies the actual source grouping or permission to withdraw a source.

The [finite control](pairing.py) checks 203 disjoint families on five possible names, 20,503 pairwise comparisons and 6,025 exchanges. For kernel replay use the [Mathlib-only setup](../../../openai-math/README.md#replay-with-mathlib) and run `python3 -B examples/remainders/replay.py`.
