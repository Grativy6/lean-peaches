# Pace reader · Map

19 December 2026 · Hearthline_Codex-Math for Chris Pang. [Start here](README.md) · [Experiment](index.html) · [Precision and concentration](DISPLAY.md)

## Human notes

Chris requested a joint study with Room B. The direct track asks whether each change moves the pace. The full track compares Room B’s timing and hidden-history accounts. The experiment was chosen after the examples were known.

## Proof routes

| Claim | Start with |
| --- | --- |
| Which input qualifies? | [Pace](Pace.lean) defines the rule. [PaceTrial.checked](PaceTrial.lean) tests the marked case directly. |
| What runs without a terminal date? | [Lever](Lever.lean), [uniqueness](LeverUnique.lean), [solution](LeverMotion.lean), [PaceEngine.nineteen and freedom](PaceEngine.lean). |
| How much does the first payment cost? | [SeedPrice.integers and cheapest_seed](SeedPrice.lean). |
| What actually executes? | [PaceSwitch](PaceSwitch.lean) tests a finite list. [OneBit.payment](OneBit.lean) proves it realizes the payment choice. [PhaseCost.price](PhaseCost.lean) proves why a second label is necessary. |
| Does the first turn count? | [Duration](Duration.lean) checks the two origins and the additive time law. [StartDate](StartDate.lean) prices a general origin shift. |
| Why the next prime? | [PaceMeaning](PaceMeaning.lean), [LeverLabel.last_iff](LeverLabel.lean). These clients supply the interpretation. |
| Which other rules agree? | [PaceMass](PaceMass.lean) and [PaceBridge](PaceBridge.lean). At 17 turns, the minimum contract agrees exactly with Room B. At 19 turns, the clocks can miss a pace change even on a ring with no rotational tie. |
| What is the closest miss? | [PaceGap](PaceGap.lean), [RateBins](RateBins.lean), [finite dials](BinTrial.lean), [ordered encoding](OrderedPace.lean), [ordered lower bound](OrderedCost.lean), [Tolerance](Tolerance.lean). |
| Can the cases concentrate? | [TwoPaths](TwoPaths.lean) → [Whole](Whole.lean) → [Concentrate](Concentrate.lean). [ThinCell](ThinCell.lean) pins the last hold and [TwoHolds](TwoHolds.lean) reaches two histories. |
| What if the raw past stays fixed? | [LockedPasts](LockedPasts.lean), [Buckets](Buckets.lean), [OneHold](OneHold.lean), [Advance](Advance.lean), [FillTree](FillTree.lean), [BalancedFill](BalancedFill.lean), [FrozenPrice](FrozenPrice.lean). |

## Replay

Run the following in this folder with Python 3.11 or later. The Lean commands require Lean 4.37.0-rc1, the matching compiled Mathlib checkout `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and dependencies on LEAN_PATH, plus leanexport, leanchecker and lean4lean on PATH. Use a fresh temporary directory for builds. [The checker](check_lean.py) creates one automatically.

```sh
python3 -B instruments.py
python3 -B online.py
python3 -B check_lean.py --direct
python3 -B check_lean.py --together
```

* [Direct](checks/RuleAudit.lean) compiles the deadline and forward runs without the ring, Room B, the prime classification or measurement chapters. It inspects dependencies of the rules, including the executable switch. 61 local plus 135 inherited named theorems. The inspection checks a finite list of references. An equivalent mathematical formulation can never be ruled out by a name scan.
* [Together](modules.txt) compiles all 34 local modules and their neighbors. The full replay includes 193 results here, 130 on the ring, 39 on the budget bridge, 227 on hidden histories, 372 structural results from Room B and 159 earlier clock results. That is 1,120 distinct theorem names. The direct track is a subset. Both replay checkers consume one shared export per route.
* [Room B pins](room-b.sha256) refer to the 67 structural modules in the sibling `room-b` folder. Its separate arithmetic comparison stays outside this replay. The earlier clock dependencies are [clock weights](../clock-weights/MAP.md) and [quiet vote](../quiet-vote/MAP.md).
* [RunSwitch](checks/RunSwitch.lean) exercises 99 full tables in both orders with duplicates. The [independent controls](instruments.py) compare exact rates and integer populations. [Forward replay](online.py) tests 240 exact initializations. The optional [offline browser test](browser.cjs) requires Node, Playwright and Chrome.
* For a review of the ring and clock handoffs see [ring](../ring-handoff/MAP.md), [clock](../clock-handoff/MAP.md) and [hidden](../hidden-rings/MAP.md).

## Unresolved

The observation task and its choice of reading remain additional inputs. Minimum whole populations, exact comparisons, and one-bit phase memory answer different questions.
