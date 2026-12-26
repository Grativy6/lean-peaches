# Before the line goes quiet

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the four-office desk](index.html) · [Proof map](MAP.md) · [Common terms](common/Grants.terms) · [Rust](rust/catalog.rs)

## Human notes

A customer buys nine service checks. Four offices can use that allowance while disconnected. Every office receives an integer grant in advance and can approve only up to that much. If every desk uses its full grant, their total must still be safe.

**Exactly 220 possible plans** are needed to accommodate every demand pattern of total at most nine, provided the allocator knows enough to choose a suitable plan before the offices separate. Eight bits can name a plan. That number is just an index in a shared catalog. It supplies neither the forecast nor authority to start service.

## What the exercise shows

Plan 17, using zero-based numbering, reserves 0, 1, 7 and 1 checks at A through D. Start with requests that match it. Move one request from C to A.

The customer still needs exactly nine checks. A must put the new request on hold. C still has an unused unit. Select **Find a plan for this demand** to see what a better prediction would have made possible. The interactive plans represent separate starts. If any work has already occurred, this exercise provides no permission to start the count over.

## Why 220 is the limit

An admissible plan is a row of p nonnegative numbers with total at most r. A demand fits it exactly when every request count is at most the corresponding grant. This rule assumes local accounting and hard limits.

A full demand of total r can fit only the identical plan. Each would-be larger grant must be paid for with a smaller grant somewhere else. Every distinct full demand therefore forces its own plan number. Conversely, every demand below r can be made full by adding all spare units to the first office. Looking up that plan in a list of full allocations is sufficient.

For p ≥ 1, the full allocations are the weak compositions of r into p parts. Arrange r units and p−1 dividers in a line. The number of units before, between and after the dividers gives the full allocation. Choosing the dividers gives C(r+p−1,p−1), in particular C(12,3)=220. The formal result uses the following recurrence and an invertible enumeration.

| Condition | Number of plans |
| --- | --- |
| Only one desk, or no units | 1 |
| Otherwise | Number with first desk empty, plus number with one unit removed from a positive first desk |

Order the entries with zero first, then one, and so on. The first group is a catalog on one fewer desk. The rest are the catalog on the same desks with one fewer unit, with one restored to the first desk. Both provers verify the encoding and decoding directions for arbitrary positive numbers of offices. There are 715 demand patterns including partial requests in the four-office example, but only 220 plans are needed.

## The quantifiers affect the service promise

A plan chosen for each expected demand is a different promise from one plan covering every future demand. A single safe plan covers every admissible demand exactly when there is just one office or the shared allowance is zero. This limitation concerns isolated, fixed local grants. A live handoff changes the available evidence.

## An executable failure case

Take any two different full plans. Before any spending, let each branch independently choose whether it has received the replacement. With four branches there are 16 possible snapshots. Rust tried all 16 for all 48,400 ordered pairs of plans.

Every one of the 48,180 changes between distinct full plans allowed an unsafe snapshot. The worst possible total was 18. Both input plans separately authorize just nine. This is a finite test of a particular mixed-version model, outside the catalog theorem.

## Run the terminal version

The executable accepts 1–6 offices and caps 0–12. Plan numbers start at zero. A plan number outside the published catalog is invalid. Rust checks that a row passed to index has exactly the full total. Demand accepts partial rows. Serve consumes no real units. Switch reports the greatest allowance in any mixture of two versions.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/catalog.rs -o "$scratch/catalog"
printf 'plan 4 9 17\nindex 4 9 0 1 7 1\nserve 4 9 17 1 1 6 1\ndemand 4 9 1 1 6 1\nswitch 4 9 0 219\n' | "$scratch/catalog"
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

How much of a shared limit needs to stay unallocated during a change of plan? What evidence must arrive before an increase is safe?
