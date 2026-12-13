# EEEOEEE and the clock hidden in 137

**Empirical Evidence Environment Of Established Experimental Evaluations**

Chris Pang proposed a new name for science. Count the initials. Six E’s,
one O, and the same seven letters in either direction. Now give them a job.

**E** halves an even number. **O** starts from an odd number and applies
3n+1. One clock stops there. The shortcut clock includes the halving
that always follows. Starting at 40, both clocks accept all seven letters.

| Clock | EEE | O | EEE |
| --- | --- | --- | --- |
| Ordinary | 40 → 20 → 10 → 5 | 5 → 16 | 16 → 8 → 4 → **2** |
| Shortcut | 40 → 20 → 10 → 5 | 5 → 16 → 8 | 8 → 4 → 2 → **1** |

Someone who has only the start and the word cannot tell which answer
to report. One bit identifies the clock. What if you have only the finish?

## Run the word backward

From the repository root, try any natural number in place of 137.

```sh
lean --run examples/clocks/EEEOEEE.lean 137
```

**2,920 → 1,460 → 730 → 365 → 1,096 → 548 → 274 → 137**

The finish determines the clock **and** the start. Divide it by three.
Write q for the whole-number quotient.

| Remainder | Clock | Start |
| ---: | --- | --- |
| 0 | Neither clock can finish here | None |
| 1 | Shortcut | 128q + 40 |
| 2 | Ordinary | 64q + 40 |

For 137, q is 45 and the remainder is 2. The ordinary start is
64 × 45 + 40 = 2,920. Both 365 and 137 leave remainder 5 modulo 12,
the checkpoint used in [Collatz Marks](https://github.com/Grativy6/lean-collatz).
In fact, every ordinary reading with both marks has the form
768j + 616 → … → 36j + 29. Here j = 3.

[EEEOEEE.lean](EEEOEEE.lean) proves the forward and inverse rules for
every input to this word. [ClockEvidence.lean](proofs/ClockEvidence.lean)
checks the same example against the Lean PEACHES definitions of an
open question and a decodable one.

## Three more experiments

Each program below also runs by itself with Lean 4.

### Can a sentence turn around?

> Examples explain equations. Often, equations explain examples.

Read it backward one word at a time, ignoring case and punctuation.
Now try “Evidence explains events. Often, events explain evidence.”
One **s** spoils the symmetry, even though the initials survive.
[Verbs.lean](Verbs.lean) checks the words and tests a mathematical
implication in both directions. The number six breaks one converse.

```sh
lean --run examples/clocks/Verbs.lean
```

### Does a second visitor arrive?

A visitor starts at a smaller positive number. It can take a different
number of ordinary ticks to reach the same value as the original.
The allowance counts extra odd operations at contact. A rung pairs an
odd operation with its compulsory halving. Take two exact climbs with
one additional halving between them. Look through the first halving
after the second peak.

[VisitorCard.lean](VisitorCard.lean) takes the two climb lengths r and s,
an allowance d from 0 through 10 and the original start’s remainder
modulo 3^d. The first climb has at least two rungs, the second at least
one. These are supplied observations. An optional `double` means the
second peak is divisible by four. A `single` means it halves only once.

```sh
lean --run examples/clocks/VisitorCard.lean 7 2 9 12301
lean --run examples/clocks/VisitorCard.lean 7 2 9 12301 double
lean --run examples/clocks/VisitorCard.lean 7 2 10 51667 double
```

Without the flag the first answer is open. With the double exit the
first visitor arrives on the original’s twentieth step. Its own clock
reads 43. On the [five designated labels](https://github.com/Grativy6/lean-collatz/blob/16be061f3c6538be07f32427650c8d9e0d6b0791/docs/VISITORS.md)
the tenth trit can settle a different question. At ten extra odd
moves, is that visitor still alone? In this example 51,667 has the
same nine low trits as 12,301 and gives a second visitor at tick 45.
[Proof of the reading boundary](proofs/VisitorCardProof.lean)

### How long can the first meeting wait?

[PairDelay.lean](PairDelay.lean) compares starts with the same 25 low
bits. Repeat a four-rung climb and a one-rung climb three times.
The first start meets a smaller partner on step 41. The second is
still waiting. Both statements use an allowance of zero extra odd moves.

```sh
lean --run examples/clocks/PairDelay.lean 3 1568303
lean --run examples/clocks/PairDelay.lean 3 35122735
lean --run examples/clocks/PairDelay.lean power 7 2281555240181866
```

The third command represents 3^d + 6 by its exponent d. The reader
uses modular powers to test the record with 54 bits. Lean checks that
the first qualifying meeting is at step 89 with d extra odd moves
available. The smaller partner takes 60 steps.

Ordinary mode takes the number of repeats, the start and an optional
allowance d. The start must read zero or one modulo 3^d. Power mode
takes a repeat count and exponent d ≥ 2. Both modes require at least
three repeats and one of the two specified terminal classes. An
out-of-scope input returns status 2. A checked absence through a
deadline leaves later meetings open. [Proof](proofs/PairDelayProof.lean)
· [General theorem and construction](https://github.com/Grativy6/lean-collatz/blob/16be061f3c6538be07f32427650c8d9e0d6b0791/docs/PAIRED-DELAY.md)

### This time 137 is a clock reading

With eleven repeats and zero extra odd moves, the first contact is
at **step 137**. The selected smaller visitor takes 108 steps. The
[proof of both paths](proofs/PairDelayProof.lean) also excludes every
earlier qualifying contact.

```sh
lean --run examples/clocks/PairDelay.lean 11 4317967655710512465309231
```

| Start | Ordinary steps | Common value |
| ---: | ---: | ---: |
| 4317967655710512465309231 | 137 | 934630609852123220262825466 |
| 2917919221138573271530663 | 108 | 934630609852123220262825466 |

## The visitor lab

A smaller checkpoint can meet a larger one without ever sharing
its clock. The ordinary rule sends an odd number to 3n+1 and halves
an even number. A shortcut folds the forced halving into the odd
step. Each page names its clock and which smaller starts qualify.

From the repository root, try this short sequence with plain Lean 4.

```sh
lean --run examples/clocks/MovingCut.lean --read 6653
lean --run examples/clocks/DirectColumn.lean --column 137
lean --run examples/clocks/ThreeClocks.lean --read 12 0 12 0
```

The first command produces two targets with opposite answers.
The second measures what remains open in a whole family.
The last identifies a reading no checkpoint could have sent.
Each linked guide uses commands relative to this folder.

| What would you like to know? | Example |
| --- | --- |
| Can a missing binary digit matter after the third step? | [Moving target](MOVING-CUT.md) |
| Can a visitor arrive before the target moves? | [Three prices at 137](DIRECT-COLUMN.md) |
| Can three paths agree on every requested parity and still have different meeting times? | [Three first times](THREE-CLOCKS.md) |
| Who can reach the 415 deadline? | [The unique visitor](ONE-VISITOR.md) |
| Do seven halvings tell me what the meeting cost? | [Two prices](MEETING-PRICE.md) |
| What can change when the allowance goes from eleven to twelve? | [Parity twins](PARITY-TWINS.md) |
| Does one more ternary digit change the local score? | [137 and 225](THIRD-TRIT.md) |
| Can the final score hide an earlier crossing? | [Earlier score](EARLIER-SCORE.md) |
| How many visitors arrived at the first meeting? | [Four or five](GUEST-CLOCK.md) |
| Which missing digit actually matters? | [Partial observations](FORK-READING.md) |
| Can the preferred branch change at the next block? | [Nine versus ten](FIVE-CHOICE.md) |

The number 137 plays different roles here. It can be a clock
reading, an index or the remainder of the target. The kind of
reading is part of what the receiver needs to know.

## When a clock can move

The first four experiments ask whether a smaller checkpoint can arrive on time under a stated allowance of extra odd updates. The last lets the target time depend on the start.

| Question | Example | Try it in a browser |
| --- | --- | --- |
| Can more time make a definite answer uncertain? | [Fourth tick](FOURTH-CARD.md) | |
| Can one more digit resolve the first visit at five or six? | [First visit](VISIT-CARD.md) | [16 cards](VisitCard.html) |
| Can a one-bit answer require a comparison with the original number? | [Sixth tick at zero allowance](SIXTH-TICK.md) | |
| Is knowing a price is enough cheaper than finding the minimum? | [Fourteen readings](PRICE-CARD.md) | [Price cards](PriceCard.html) |
| If a meeting is certain, which clock shows it? | [The moving bit](SWITCH-FORK.md) | [Two clocks](SwitchFork.html) |

The individual guides give commands from this folder. From the repository root try the following.

```sh
lean --run examples/clocks/SwitchFork.lean 61 210013
```

Both starts retain 32,757 modulo 65,536 and have the same climb length. The two sufficient clocks require opposite visitors. This comparison concerns the stated clock pairs. Earlier meetings may exist.

## Optional proof replay

The standalone programs above need only Lean. The cross-project proofs
use the [pinned Collatz Marks source](https://github.com/Grativy6/lean-collatz/tree/16be061f3c6538be07f32427650c8d9e0d6b0791)
and its Lean 4.33.1 toolchain. From the Lean PEACHES root, with Git,
Python 3 and Elan available, choose a new sibling directory for the
Collatz checkout.

```sh
git clone https://github.com/Grativy6/lean-collatz.git ../collatz-clocks
git -C ../collatz-clocks switch --detach 16be061f3c6538be07f32427650c8d9e0d6b0791
python3 examples/clocks/replay.py ../collatz-clocks --fetch-cache
```

The [replay script](replay.py) verifies the Collatz source manifest,
builds the imported proof modules and checks the receiving proofs
and their axiom dependencies. [Initials.lean](proofs/Initials.lean)
also compares the letter convention with the Collatz route library.
The script uses temporary build products for the receiving proofs.
The replay covers 163 named declarations in 23 clients. It builds the
Collatz library, which is substantially larger than the standalone examples.
You can omit `--fetch-cache` with the libraries already built.
The replay is independent of the RH reconstruction, models and stamps.
The unrestricted Collatz conjecture remains open.
