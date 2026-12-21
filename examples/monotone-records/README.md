# One bit of warning

[Play the first move](index.html) · [Build a track](index.html#bench) · [Proof map and replay](MAP.md)

A meter that can only move forward can keep several copies of the same answer. Which copy should it choose? The writer must make that decision before it sees what comes next.

## Try six steps at a time

The track has 17 addresses, numbered from 0 through 16. These are **addresses**, each holding a single **label**.

```text
address   0  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16
label     0  1  0  0  0  0  0  0  0  0  0  0  0  0  1  0  1
```

Start at address 0. On every request stay still or advance by at most six addresses. Land on the requested label. A repeat is an opportunity to travel.

Both messages start with **00** followed by the same positive number of **1**s. Both end five requests later.

| Ending | First two addresses | During the 1s | Last five addresses |
| --- | --- | --- | --- |
| 00101 | 0, 0 | 1 | 7, 13, 14, 15, 16 |
| 01111 | 6, 12 | 14 | 15, 16, 16, 16, 16 |

Why must they start differently? If the first zero stays at 0, the next zero gets at most to 6. The first 1 has to land at 1. While the ones continue, 14 stays out of reach. From address 1, a zero and another one cannot get you to 14. Ending B fails.

If the first zero leaves, it lands at 2 or beyond. The writer cannot return to 1. By the time the repeated ones finish, it has used the first of the last two ones or gone farther. Ending A still needs two fresh transitions to 1. Only one remains.

The two messages have equal length. Make the shared run longer than any proposed preview. A writer could remember its entire past, know the length of the message and see that preview. It still cannot choose a first address that works for both.

## One bit works for every writable message

The example generalizes to every step limit J ≥ 2. Put ones at 1, 2J+2 and 2J+4, fill everything else with zeros, and stop at 2J+4. [Horizon.clash](Horizon.lean) rules out every fixed preview on that single track. Extra zero padding at the far end does not save it.

Now let a helper see the whole message. For **every binary track** of at most 2J+5 levels and **every** message with a legal path, [Advice.sharp](Advice.lean) needs just two instructions.

- **Wait.** Stay at 0 until the label changes, then leave.
- **Go.** Leave right away.

Choose Go if a legal run can leave on the first request while writing the initial label. If an initial repeat could leave later, the writer could move to that copy immediately and wait there instead. Otherwise Wait is safe. A first request that already differs from the initial label always requires a move.

Once past zero, at most 2J+4 levels remain. Pick the earliest available run of the requested label, then slide to the end of that run or the step limit, whichever comes first. The proof covers every remaining continuation. The helper bit selects an action. Producing it can require access to the distant future.

## When is the future necessary?

A **live writer** must succeed on every message that is individually writable on its track. It sees each request in turn. An offline route can use the entire message. The following are worst-case guarantees over tracks of a given size. An individual long track can still be easy.

| Labels | Repeated requests | Step limit | Largest length where every track works live | With d future labels |
| --- | --- | --- | --- | --- |
| Two | May move | J ≥ 2 | 2J+4 | 2J+4 for every finite d |
| Two | Must stay | Any | All lengths | All lengths |
| Three | May move | J ≥ 2 | J+1 | J+1+min(d,2) |
| Three | Must stay | J ≥ 3 | J+2 | J+2 |

Below the indicated step limits, every length works. One label is trivial. The upper guarantees in the three-label rows work over any alphabet. The counterexamples need only three distinct symbols. Preview counts future requests beyond the current one. The positive constructions can serve every step without knowing the message length. The negative examples already break the first decision with the length supplied.

For two labels with frozen repeats, every change must flip the bit. From a valid address, feasible messages are exactly those whose number of flips fits the remaining capacity. With free repeats the spacing matters as well. [Mirror.two_changes](Mirror.lean) is the key to the longer binary guarantee. On the stated short suffix, if an earlier occurrence can change away and back before reaching a later copy, it can handle all of that copy’s continuations. The first available run therefore wins on short tracks.

At J = 2 the three-symbol tracks `0102`, `01012` and `010012` need one future label, two future labels and more than any fixed preview respectively. Freeze repeats and the binary problem becomes easy for all lengths. With three symbols the six-level track `101002` already defeats every fixed preview at J = 3.

## Why ordinary memory cannot rescue a failing track

[Desk.past](Desk.lean) proves that whenever a live writer exists, one that ignores its entire request history works too. It knows the fixed track and the rules, its current address and the requested symbol. The address itself can retain information about the past.

The executable checker builds two tables from right to left. For two copies of the same label, the first table asks whether a writer at one can match every move from the other when shown the destination. A challenge that stays put can be matched by staying put. The second table asks for **one** move for each requested label that can match every legal alternative and still permits a live writer. This time the challenger keeps the destination private.

The proof goes both ways. A working history-dependent writer supplies these choices by considering the same first response on all possible continuations. Conversely, each compiled move retains all continuations and lands at another live address. Induction on the remaining message gives a writer that never needs to look back. [Desk.exact_check](Desk.lean) covers the empty track as well.

## Human notes

Chris Pang asked Hearthline_Codex-Math to follow the pulse-17 privacy question on 19 December 2026. This is a new discrete model motivated by a meter that can only accumulate credit. The input already supplies each requested label. No energy conversion, cost for preview, or physical implementation is assumed.

## Unresolved

The first difficult length has a sharp one-bit answer. How much advance information can a much longer track demand? How much history can the physical address reveal, even when its label is shared?
