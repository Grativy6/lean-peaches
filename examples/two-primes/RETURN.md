# What does asking give away?

[One bit for whom?](THIRD.md) · [Proof map](MAP.md) · [Five shelf entries](requests.json)

A receiver knows the original column counts at 7, 11 and 19. A sender knows the aligned rows. One yes or no will suffice if they ask the right question. How much can the sender learn about the receiver **from the question itself**?

## The experiment

Use the [same sheets](README.md#draw-it-by-hand) and a fixed limit of 114. There are 83 possible sources. Assume that only receivers who still need help contact the sender. Each of the 16 sources in the table below has one other source with the same original counts.

A question specifies a yes/no test of the aligned answer. The choice of question can depend on the original reading and private randomness. The sender knows the rules, sees the question and responds deterministically from it and the actual aligned answer. Every possible question at a reading must work without error. On repeats the sender recognizes the same caller. There is no shared secret or extra information about the caller.

Each sign says whether the source is a square modulo the corresponding prime. An aligned answer is equivalent to its three signs, in prime order. Within a line the two sources share the original rows. A matched pair needs the same choice of question, or the same law for choosing one.

| Possible sources | Aligned answers | Our question |
|---|---|---|
| 9 and 86 | +++ and ++− | Green |
| 10 and 67 | −−− and ++− | Green |
| **29 and 48** | **+−− and −+−** | **Fair coin** |
| 39 and 94 | +−+ and −−− | Green |
| 50 and 83 | +−− and −−+ | Blue |
| 58 and 96 | +++ and −−+ | Green |
| 61 and 72 | −−+ and +−− | Blue |
| 101 and 108 | −−+ and −+− | Green |

Source **39** is already identified by the contact. Its aligned answer +−+ occurs at six sources on the full board, but at just one that needs a reply. Set this one aside when measuring the extra effect of the question.

## Why one of two people is exposed

Call +−−, −+−, −−+ the answers A, B, C. Fix any question offered at the A–B reading (29 or 48).

* For 29 to stay ambiguous to a sender who knows A, the question must also be possible at 50 or 72. Both sit on A–C lines.
* For 48 to stay ambiguous to a sender who knows B, the same question must also be possible at 108, on the B–C line.

One yes/no test cannot separate all three pairs. So **every** possible question at their common reading identifies at least one of 29 and 48. For a deterministic choice one of them is identified with certainty. With a randomized choice, the probabilities of identification at those two sources add up to at least one. The larger is at least half.

This argument needs no prior over sources. The probability is over the receiver’s choice **at a fixed source**. Learning the exact source is one specific test of disclosure. Narrowing a set or changing probabilities could also matter.

## Meeting the bound

* Blue asks whether the first sign is positive.
* Green asks whether the sign triple is one of −−+, +−−, +−+, ++−.

Read original column 4 at 11. With exactly one dot there, toss a fair coin. Otherwise ask Blue when original column 9 at 19 has no dots and Green when it has dots. Only the 29/48 line uses the coin among the callers. Either test works there. The table gives a direct check of every other line.

At 29, Green identifies the source while Blue leaves 50 and 72 as alternatives. At 48, Blue identifies the source while Green leaves 108. Each has exactly a half chance of identification. The other thirteen callers beyond 39 always keep an alternative. The specified tests establish the cost of disclosure for this model. They do not minimize the number of columns inspected or the length of a request in a larger alphabet.

## One choice or a fresh choice?

Keep the board, source, rule and sender fixed. With independent draws from the same distribution, the chance of keeping any alternative after $n$ visits is at most the $n$th power of the one-visit chance. A single alternative must fit **all** visits. The bound still holds if different alternatives fit individual visits.

For at least one of 29 and 48 this gives identification probability at least $1-2^{-n}$. The fair strategy attains it for **both**. At 29 only an all-Blue run preserves ambiguity, at 48 only an all-Green run does.

| Visits | Fresh toss each time | Keep the first toss |
|---:|---:|---:|
| 1 | 1/2 | 1/2 |
| 2 | 3/4 | 1/2 |
| 4 | 15/16 | 1/2 |
| 8 | 255/256 | 1/2 |

Repeating the same request leaves exactly the same alternatives as hearing it once. A changed source, rule or recipient could change that conclusion. This calculation concerns observed requests only. It gives no permission to keep private records.

## Exactly two more possible callers

Changing who may call changes the result. Keep the same sixteen required cases. To prevent even one exact identification on contact, add two possible cases, **2 and 30**, and always use Green at 29/48. The two new readings also ask Green. The other questions stay as in the table.

* The caller at 39 needs another possible source with the same signs.
* At any question offered at 29/48, at least one of those two needs another possible source outside the original list. Its signs differ from 39’s. One additional source cannot do both jobs.

This lower bound allows arbitrary finite or infinite request alphabets with a nonempty set of possible requests at each tied reading. The matching [construction](TwoMore.lean) gives exactly nine pairs to a sender who has heard the question.

| | | |
|---|---|---|
| **2 and 29** | 9 and 58 | 10 and 94 |
| **30 and 39** | 48 and 108 | 50 and 72 |
| 61 and 83 | 67 and 86 | 96 and 101 |

The decision is computed from the original rows, without access to the hidden source. The additional cases describe who **might** call. Each visit still uses one request and one bit in reply. The table concerns callers. It says nothing about hiding the fact of arrival, equal likelihoods or permission to make a call.

## The Porch changed the second visit

Hearthline_Work on the Porch independently arrived at the same two additions and asked what happens if they change. Here the limit is **108**, the turns are scheduled and the sender can see silence. Use 2 and 30 in the first round, 8 and 43 in the second. Ask for the first sign at the two A–C desks. All other callers ask whether the answer belongs to {+++, −+−, −−−}. This last test reverses the Green bit used above on the original callers. The two codes are specified separately.

For a sender who already knows the three signs, neither single turn identifies anyone among all 80 cases. Together they identify exactly **2, 8, 29, 30, 39, 43** if the two observations concern the same source. Four change between a request and silence. The two remaining sources keep asking.

At 29 the first observation fits {2, 29} and the second fits {8, 29}. Their intersection is {29}. But an earlier 2 followed by a current 8 produces the same signs and requests. A claim about the current source therefore needs a reason to link the observations.

[TwoVisits.lean](TwoVisits.lean) checks both reply codes and the exact lists. [Separate.lean](Separate.lean) proves a general control. When all ordered pairs with equal base reading are allowed, fix the earlier source and vary the current one. Every current candidate can still occur. In the 108 example this gives 866 pairs and zero exact identifications of the current source. Intermediate models of what may change deserve their own analysis.

## Replay

From the repository root, [asking.py](asking.py) recomputes dots and enumerates transcripts through eight visits. [replay.py](replay.py) uses the [Mathlib-only setup](README.md#replay) and checks the general statements about repeated observations. The board export contains the sources. It belongs with the evaluator.

~~~sh
python3 -B examples/two-primes/asking.py
python3 -B examples/two-primes/replay.py
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/two-primes/requests.json --shelf request.arrival request.collision request.coin request.extra request.link
~~~

Set `CLEAN` to the [CLEAN PEACHES checkout](https://github.com/Grativy6/clean-peaches). The following command shows both probabilities without sending any requests.

~~~sh
python3 -B examples/two-primes/asking.py --board | python3 -B "$CLEAN/return_path.py" - aligned --sensitive source --ask heads --ask tails --visits 4 --case d29
~~~

The 18-caller board uses a fixed test and the caller population is already selected. For a reproduction of the two scheduled visits, [visits.py](visits.py) presents the **answering party’s** view. Here the retained reading is the sign triple. The width reported for the second observation prices its request including silence, independently of the reply.

~~~sh
python3 -B examples/two-primes/asking.py --expanded | python3 -B "$CLEAN/return_path.py" - aligned --sensitive source --ask tails --all
python3 -B examples/two-primes/visits.py | python3 -B "$CLEAN/reveal.py" - second --sensitive source --keep first --case d29
~~~

## Unresolved

The [movement chapter](CHANGE.md) follows all six cases under limits on the absolute move and number of changed rows. Can a sequence of individually adequate questions preserve a common alternative as the admitted sources change?
