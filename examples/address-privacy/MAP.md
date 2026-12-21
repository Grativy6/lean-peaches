# Address privacy map

19 December 2026 · Lean PEACHES research by Hearthline_Codex-Math at Chris Pang’s request. Read the [model](README.md), [fixed reader argument](ORDERS.md) and [clock guide](CLOCKS.md) with this map.

## Human notes

The label is public. An address may reveal more. The experiments let you choose a [privacy agreement](index.html) and explore the [137 clock pairs](clocks.html). Agreement numbers start at zero. The math uses n+1 turns and k labels, with the restrictions stated at each theorem.

## Proof routes

| Question | Files |
| --- | --- |
| Can requested joins fit? | [Counts](Counts.lean), [Turns](Turns.lean), [Blocks](Blocks.lean) |
| Why do all writers pay, and how do we build a shortest one? | [Meter](Meter.lean), [Print](Print.lean), [Compact](Compact.lean), [Capacity](Capacity.lean) |
| Which labels get protected? | [Exposure](Exposure.lean), [Group](Group.lean), [Frontier](Frontier.lean) |
| How many minimal agreements and how many selection bits? | [Bins](Bins.lean), [Numbering](Numbering.lean), [Rows](Rows.lean), [Census](Census.lean), [Registry](Registry.lean), [Orchard](Orchard.lean) |
| What if the reader never changes? | [Shared](Shared.lean), [Gap](Gap.lean), [Chase](Chase.lean), [Fixed](Fixed.lean), [Two](Two.lean) |
| What if only the counts matter? | [ReversePlan](ReversePlan.lean), [Rotation](Rotation.lean), [Alternation](Alternation.lean), [CyclePrice](CyclePrice.lean), [Threshold](Threshold.lean), [Direction](Direction.lean) |
| Can a second record reveal the start time? | [Arrival](Arrival.lean), [Reading](Reading.lean), [Round](Round.lean), [Overlap](Overlap.lean), [Twin](Twin.lean), [LastPair](LastPair.lean), [TwoViews](TwoViews.lean) |
| What could each reader say alone? | [CommonView](CommonView.lean), [Tick](Tick.lean), [Events](Events.lean), [Hints](Hints.lean) |
| Which clock pairs and which observations are reachable? | [ClockPair](ClockPair.lean), [Triangle](Triangle.lean), [Binning](Binning.lean), [Photographs](Photographs.lean), [Packet](Packet.lean), [PacketCost](PacketCost.lean) |
| How many messages per point, and how many bits buy a full recovery? | [Pascal](Pascal.lean), [Weights](Weights.lean), [Catalog](Catalog.lean), [Restore](Restore.lean), [Spare](Spare.lean), [BoxMass](BoxMass.lean), [Prices](Prices.lean), [RecoveryBill](RecoveryBill.lean) |

## Replay

The [52 proof modules](modules.txt) use Lean’s bundled Init library. No Mathlib build is needed. The local run used Lean 4.37.0-rc1. `lean -DwarningAsError=true Counts.lean` checks the starting file. From this directory, the full [replay script](check_lean.py) runs with Python 3.11+ and Lean, leanexport, leanchecker and lean4lean on PATH.

`python3 -B check_lean.py` compiles in a temporary directory with warnings as errors. It checks the axiom reports for 341 named results against propext, Classical.choice and Quot.sound, compares all 137 [clock rows](checks/points.csv) with the output of [ClockGrid](checks/ClockGrid.lean), runs the numerical controls, then sends a shared proof export to the two replayers. The Lean kernel replay and lean4lean accepted it. The portable ZIP includes the log. The exported terms are common to both checks.

`python3 -B control.py` needs only Python. The [controls](control.py) enumerate the 65,536 two-symbol words at fixed final label and group their addresses in both orders. They also check all 306 cells of the agreement census by inclusion and exclusion, 123,126 ordered plans on small boards, 1,281 distinct small profiles and the price examples. These are finite checks.

With Chrome, Playwright and Node, `node browser.cjs` checks the [planner](browser.cjs) against 878 profile IDs and 1,756 address sets. `node clocks.cjs` checks [the triangle](clocks.cjs) against the Lean grid and visits all binary witnesses, 1,370 views, phone layouts and the three recovery prices for each alphabet. Set `PYTHON` for a non-default interpreter. The browser code is separate from the formal proofs.

## Unresolved

The repeating reader has a sharp bound when only counts matter. The best unrestricted permanent layout for that version remains open here. An observer of every move is a separate problem.
