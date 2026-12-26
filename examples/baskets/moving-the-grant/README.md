# The cost of changing hands

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Change the allocation](index.html) · [Proof map](MAP.md) · [Paired terms](common/Bridge.terms) · [Simulator](rust/transition.rs)

## Human notes

Two plans each allocate a customer’s nine service checks. Office C gives one check to A. Who has the right to use it while messages are in transit?

**For a change between two full allocations, the worst excess from an uncoordinated switch equals the smallest amount that must be held at a common safe intermediate stage.** Both equal the number of units moved. This measures capacity at that stage, not how long the change takes.

## Try a one-unit transfer

Plan IDs use the earlier four-office catalog. The numbers are absolute limits, including previous use. No new allocation resets the counters.

| Row | A | B | C | D | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| 17, old | 0 | 1 | 7 | 1 | 9 |
| 70, new | 1 | 1 | 6 | 1 | 9 |
| A updates before C | 1 | 1 | 7 | 1 | 10 |
| C reduces before A increases | 0 | 1 | 6 | 1 | 8 |

Four of the sixteen local version selections exceed the cap. B and D can each adopt either version without affecting the amount. Try **Spend all old rights**. With seven checks already used at C, the proposed absolute grant of six is impossible to honor. Reordering the messages cannot change that history.

## What counts as a safe change?

Fix a positive number of desks and cap r. Use nonnegative integer grant rows x and y of equal length. In a direct change each desk may independently have its old or new complete version. A change is safe if the total of every such mixture is at most r.

Form H from the larger value at every position and L from the smaller. H is a possible snapshot, and every other snapshot is below it. Thus a direct rollout is safe exactly when the sum of H fits. When both plans already allocate the full cap, that happens exactly when the plans agree.

Now allow a common interim row w. In the first stage every office can be on x or w. In the second, each can be on w or y. The model requires a barrier between the stages. A stale copy of x cannot coexist with new increases from y unless the same numeric grants also fit one of the two stages.

With x and y full, the first stage requires w ≤ x at each office, and the second requires w ≤ y. Together they are equivalent to w ≤ L. So L is feasible and it is the unique interim row with largest total. Waiting for confirmation that old rights have been retired is an assumption on the process. The proof does not deliver that confirmation.

## Price and spending

Let D be the sum of the positive increases from x to y. Since the endpoint totals agree, D is also the sum of the decreases. Each moved unit appears once on either side of the difference.

- A direct rollout can expose r + D rights.
- The best safe interim plan has r − D rights.
- Twice D is the sum of the absolute coordinate changes.

Let u count actual use before the switch. Assuming u fits x, an interim row that acknowledges earlier use exists exactly when u also fits y. In that case u ≤ L. When it fails, even the most generous valid common interim row is too small in at least one place. The exercise treats u as a fixed input. If spending continues during the handoff, fresh evidence is needed before rights can be transferred. No stale-read, replay or transport guarantees are claimed.

## Executable check

Each line supplies four old counts and four new counts totaling nine on each side. The program prints the interim row, direct peak, first and second stage peaks, number of unsafe version selections, and counts of prior use histories that fit or fail the new limits. The original catalog program is included for checking plan IDs. Both operate locally on numbers.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/transition.rs -o "$scratch/transition"
printf '0 1 7 1 1 1 6 1\n0 0 0 9 9 0 0 0\n' | "$scratch/transition"
~~~

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

If acknowledgments come from only some offices, what increases are already earned? A single global barrier might be more conservative than necessary. The theorem concerns two complete stages and an exact, shared history of use.
