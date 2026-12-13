# Which digit would actually help?

[Run ForkReading.lean](ForkReading.lean) · [Proof of the reader](proofs/ForkReadingProof.lean) · [The 137 comparison](proofs/SameThrough136.lean) · [proof replay](README.md#optional-proof-replay)

Start with [the branch that missed](FIVE-CHOICE.md). The original path makes k four-and-one blocks, k ≥ 10. Its value x after 12k ordinary steps is 2048m+453. The start n has remainder 0 or 1 modulo 3^d. A visitor is a positive start below n. It may take any number of halvings and up to d extra odd moves compared with n at the meeting point. For d = 0 every starting remainder qualifies.

At ten blocks suppose you can recover one digit of m. Which of its four low bits would you choose?

## A single bit can finish the job

Write the bits high to low. A question mark leaves a bit unreported. From this folder, Lean 4.33.1 alone runs the examples.

```sh
lean --run ForkReading.lean 10 '????'
lean --run ForkReading.lean 10 '??0?'
lean --run ForkReading.lean 10 '??1?'
```

| Observation | Possible first meetings through 136 |
| --- | --- |
| `????` | 134, 136, or none yet |
| `??0?` | None yet |
| `??1?` | 134, 136, or none yet |
| `??10` | 134 |
| `?011` | 136 |
| `?111` | None yet |

Only one of the eight possible reports of a single bit settles this question, the **zero in position one**, counting from the right starting at zero. A one in that exact position preserves all three possibilities. Both reports carry the same number of bits.

At 11 blocks a different deadline applies. At 12 through 14 it takes four bits in the worst case. From 15 onward no further bit is needed for this deadline. Try `lean --run ForkReading.lean 15 '????'`.

The program takes a partial observation as input. The block pattern and starting remainder are assumptions. The proof covers every compatible completion, and each displayed alternative occurs above any chosen starting floor in every positive orbit component. This uses the stated hypotheses and fixed trits. The [proof replay](README.md#optional-proof-replay) separately compares 567 readings with the residue table.

## Did 137 change the answer?

At zero allowance, the original [clock lab](README.md#this-time-137-is-a-clock-reading) and the new negative-five example both report no smaller visitor at every tick through 136.

| Original start | At 137 |
| ---: | --- |
| 4,317,967,655,710,512,465,309,231 | First meeting. A smaller visitor takes 108 ticks. |
| 2,417,851,639,229,258,349,412,347 | Still clear. |

[SameThrough136.undecided](proofs/SameThrough136.lean) uses the PEACHES `OpenAt` definition. It deliberately exposes only the earlier answers. The two starts and their intermediate orbit values differ. A record containing those values would carry other information.

## Unresolved

A clear window leaves the next tick open unless further evidence settles it. The sharp timing result and the delivery of a receipt grant no authority to act. These examples require no MCP, identity or stamp.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/FORK.md) · [All clock examples](README.md)
