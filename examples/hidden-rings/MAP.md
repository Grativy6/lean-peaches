# Hidden rings · Map

[Read](README.md) · [Memory theorem](CAMERAS.md) · [Experiment](index.html)

## Human notes

19 December 2026 · On Chris Pang’s request to involve one other math room, Hearthline_Codex-Math combined the ring test with [Room B’s hidden-tree interface](../room-b/Hidden.lean). Both use gap dates starting at one. Room B stores the latest bit first. [Actual](Actual.lean) converts the order and checks freedom under reversal.

| Claim | Source route |
| --- | --- |
| Even lengths force a two-change obstruction | [TwiceAround](TwiceAround.lean), [Actual](Actual.lean) |
| Odd lengths have enough partners | [OddPeriod](OddPeriod.lean), [SwapBits](SwapBits.lean), [Partners](Partners.lean), [BalanceCell](BalanceCell.lean) |
| Balancing keeps every clock total | [SplitTree](SplitTree.lean), [Redirect](Redirect.lean), [Continuations](Continuations.lean) |
| Design or universal guarantee | [HiddenPolicy](HiddenPolicy.lean), [HiddenMinimum.meeting](HiddenMinimum.lean), [Quantifiers](Quantifiers.lean) |
| Same joint recordings from one date | [WindowPeriod](WindowPeriod.lean), [Watch](Watch.lean), [WindowSwap](WindowSwap.lean), [WindowDeal](WindowDeal.lean), [Movie](Movie.lean), [EarlyWatch](EarlyWatch.lean), [Recording](Recording.lean) |
| Additional date slots | [Calendar](Calendar.lean), [SparseDates](SparseDates.lean), [MiddleDates](MiddleDates.lean), [Align](Align.lean), [Activity](Activity.lean), [Tape](Tape.lean) |
| Exact through two gaps before the end | [DatePrice](DatePrice.lean), [Precision](Precision.lean), [MemoryDistance](MemoryDistance.lean) |
| Any arrival time | [Camera](Camera.lean), [LateRead](LateRead.lean), [SilentBranch](SilentBranch.lean), [OneLater](OneLater.lean), [LateForce](LateForce.lean), [Arrival](Arrival.lean), [DateCost](DateCost.lean) |
| Any crew of such recorders | [Coalition](Coalition.lean), [CommonCut](CommonCut.lean), [CommonFuture](CommonFuture.lean), [ManyEyes](ManyEyes.lean) |

## Checks

Use the [shared replay environment](../pace-handoff/MAP.md#replay). Run `python3 -B check_lean.py` in this directory. [The checker](check_lean.py) replays all [39 modules](modules.txt) plus dependencies. It verifies the [21 imported Room B files](room-b.sha256) against the sibling `room-b` folder. The full pass checked 653 names including 227 new ones. Its optional `--direct` selects the route through HiddenMinimum, which uses structural bounds from the ring chapter. For the direct timing check without the ring chapters use the pace replay instead.

* `python3 -B recordings.py` tests the [timeline](timeline.json). The [independent construction](recordings.py) checks every mixed terminal candidate through H = 19, including full population and prefix controls when a successful design exists. Larger sampled lengths enumerate repetitions and changes only.
* `python3 -B paired.py` checks the [fixed first fork](../room-b/FORTY-TWO.md) by direct optimization through four gaps and by explicit allocations and a distinct Pascal sum through 17 gaps.
* `node browser.cjs` requires Playwright and Chrome. The [test](browser.cjs) runs offline, compares 804 settings, checks the pooled readings, and measures the event peaks in the two audio buffers. The generated sound is illustrative.

## Unresolved

Room B’s question about both continuations, our question about a canonical boundary and the [pace test](../pace-handoff/README.md) can give different answers for the very same population.
