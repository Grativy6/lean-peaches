# The Divider Bench · replay map

[Five rows](index.html) · [42 rows](index.html#bench) · [301 decisions](trace.html) · [Human argument](README.md) · [Engineering](ENGINEERING.md)

27 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. Local B22 companion with new readings for B28–B35. The working title in the card is Where to cut. The archive is The Divider Bench, separate from Room A’s Gen 1 study.

## Follow a claim

| Question | Matched statements | Proofs |
|---|---|---|
| Which cut positions can pass? | [Interval, 4 laws](Interval.terms) | [Lean](Interval.lean) · [Rocq](Interval.v) |
| Which stamps suffice, how many fit? | [Position, 5](Position.terms) | [Lean](Position.lean) · [Rocq](Position.v) |
| Does a shortest invoice conflict give the required price? | [Quotes, 8](Quotes.terms) | [Lean](Quotes.lean) · [Rocq](Quotes.v) |
| What if the assignment changes after stamping? | [Routing, 5](Routing.terms) | [Lean](Routing.lean) · [Rocq](Routing.v) |
| Does the previous 30-row result carry across? | [Grants, 5](Grants.terms) | [Lean](Grants.lean) · [Rocq](Grants.v) |
| How many sweeps separate the required positions? | [Panel, 4](Panel.terms) | [Lean](Panel.lean) · [Rocq](Panel.v) |
| Would a missed fault fit the minimum space? | [Calibration, 4](Calibration.terms) | [Lean](Calibration.lean) · [Rocq](Calibration.v) |
| Is the single five-row test universal for both orders? | [Five, 4](Five.terms) | [Lean](Five.lean) · [Rocq](Five.v) |

[Full combined replay](results/all-proofs.txt) · 48 matching bodies including 39 laws. The Lean file set has 56 named results, Rocq 60, including helpers. Import paths start with the pinned B01 [RunNames](../which-quote/lean/pinned/RunNames.lean). Position reuses its capacity theorem. Quotes imports B29 [Shortest](../no-shorter-list/MAP.md), which imports B28 [LineItems](../which-quote/MAP.md). Grants imports the earlier [one-bit proof](../one-step-away/Seal.lean) and the new Quotes result. Calibration brings both branches together. Five uses Routing. No B30–B35 result is needed to conclude the parcel theorems.

The two Lean replays read the same export. Lean reports only subsets of propext, Classical.choice and Quot.sound. The listed Rocq results are closed under the global context, with rocqchk replay. Fourteen changed statements were rejected in their proofs per language. Checking the shared text does not prove the two languages have identical semantics. Inspect Price, success, knows, recorded and catches before transferring the conclusions.

## Run in this directory

Tested on Ubuntu with Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1. The supplied Python and Rust programs use standard libraries. Keep sibling folders in place. Add leanexport, leanchecker and lean4lean to PATH for --dual. Omit that flag for a compiler and Rocq replay without the extra Lean export check. The two smaller drivers provide the earlier pins and negative test definitions used by check_all.py.

~~~sh
python3 -B check_all.py --dual --mutate
python3 -B panel_check.py --check
python3 -B port_check.py --check
python3 -B build.py
python3 -B trace_build.py
for i in 28 29 30 31 32 33 34 35
do
  python3 -B invoices.py "$i" --check || exit 1
done
~~~

[The panel card](cards/B22/CRAB-APPLES.md) compares 124,955 queries including the finite counts. [The Rust sender](port.rs) and [Python capture reader](capture.py) supply an additional [simulation record](results/port.json) for this card. The earlier programs supply the compiler and transport helpers. Settings 0 and 3 and reverse query order are controls on the same readers. The 3,612 calls compare the reference and three deliberately changed modes, so agreement includes reproducing the predicted errors.

## Other entries on the same desk

| Original | Additional comparison | First replay on this pass |
|---|---|---|
| [B28](../which-quote/MAP.md) · [#197](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/197.md) | [4,795 queries](cards/B28/CRAB-APPLES.md) | [Original kit](results/original28.txt) |
| [B29](../no-shorter-list/MAP.md) · [#198](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/198.md) | [2,659 queries](cards/B29/CRAB-APPLES.md) | [Original kit](results/original29.txt) |
| [B30](../one-line-withheld/MAP.md) · [#199](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/199.md) | [692 queries](cards/B30/CRAB-APPLES.md) | [Original kit](results/original30.txt) |
| [B31](../how-many-blanks/MAP.md) · [#200](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/200.md) | [692 queries](cards/B31/CRAB-APPLES.md) | [Original kit](results/original31.txt) |
| [B32](../one-shared-term/MAP.md) · [#201](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/201.md) | [418 queries](cards/B32/CRAB-APPLES.md) | [Original kit](results/original32.txt) |
| [B33](../which-quotes-matter/MAP.md) · [#202](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/202.md) | [3,597 queries](cards/B33/CRAB-APPLES.md) | [Original kit](results/original33.txt) |
| [B34](../first-lost-match/MAP.md) · [#203](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/203.md) | [3,176 queries](cards/B34/CRAB-APPLES.md) | [Original kit](results/original34.txt) |
| [B35](../all-essential/MAP.md) · [#204](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/204.md) | [5,999 queries](cards/B35/CRAB-APPLES.md) | [Original kit](results/original35.txt) |

The eight new cards compare 22,028 requests. B28 to B32 add hiding and shared-term assumptions in sequence. B33 starts another branch from Redactions in B31. B34 uses B33. B35 returns to LineItems in B28 and changes the question to the cost of deletion order. In B31 the Rust comparison checks grouping and inverse indices. Python separately checked the small hidden-price examples. Earlier kits include their own scoped checks.

## Unresolved

The number of endpoint designs is a finite calculation. The theorem counts whole test lists with every cut assessed. Is the full sweep necessary when a test can reveal only some individual positions?
