# Fourteen survivors

[Open the price cards](PriceCard.html) · [Plain Lean reader](PriceCard.lean) · [Check the translation](proofs/PriceCardProof.lean) · [Replay](README.md#optional-proof-replay)

**How much extra information do we need to get the answer back?** Pick index 361 and keep no additional digits. We already know that 14 will pay. We still cannot tell if 13 will.

At index 223 the same question has more possible outcomes. With no digits, the minimum could be 13 or 14, or the start could miss through 14. Give the reader one ternary digit equal to 0. That rules out 13. A second digit now matters. A remainder of 0 modulo 9 pays at 14. A remainder of 3 modulo 9 misses.

| What we want back | Index | Smallest extra fixed-width label |
| --- | ---: | ---: |
| Whether 14 pays | 361 | 0 bits |
| Exact minimum | 361 | 1 bit |
| The three possible outcomes through 14 | 223 | 2 bits |

A label answers a specific question. The dropdown selects low ternary digits of the original lift index k. The bit counts describe the minimum binary space for a separately encoded answer. These are two different ways of carrying information.

## Try the command

```sh
lean --run PriceCard.lean
lean --run PriceCard.lean 223 3 0
lean --run PriceCard.lean 223 9 3
```

The arguments are the index s, the modulus 1, 3 or 9, and the known remainder of k. Modulus 1 means no extra digits. The standalone file needs only Lean 4.

The original start is 231,413 + 4,478,976(s + 729k). A visitor starts at a smaller number congruent to 5 modulo 12 and runs on its own clock. It must meet the target by the target’s seventh step. Price counts how many extra odd moves the visitor may spend.

## What the proof covers

All fourteen indices missed at price twelve. The proof connects the displayed prices to actual ordinary trajectories for **every natural k**. It checks the set of answers compatible with each retained reading, the yes and no verdicts and `OpenAt`. The minimum binary labels are verified through `Decodes`. A miss means no qualifying visitor by this deadline at the stated price. Higher prices are outside this table. [Removing the seven-step deadline](SWITCH-FORK.md) guarantees a visit for this whole family.

The table and viewer run offline. They grant no authority to act and write no records.
