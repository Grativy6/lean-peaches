# Same first meeting. Who else got there?

[Run GuestClock.lean](GuestClock.lean) · [Proof of the report](proofs/GuestClockProof.lean) · [proof replay](README.md#optional-proof-replay)

Imagine a colleague tells you the first meeting is at step 94. You need to invite everybody who got there. How much did the clock tell you?

## Try it

From this folder with Lean 4.33.1, run the first command for all three examples or give the reader one start.

```sh
lean --run GuestClock.lean
lean --run GuestClock.lean 270215977642229755
```

No other packages, registration or network connection are needed once Lean is available. The reader takes a positive starting number and checks the family itself. It reports a separate clock and odd-move count for every qualifying smaller start. Outside the family it makes no timing claim.

| Start | No extra odd moves | One extra odd move |
| ---: | --- | --- |
| 846,676,729,945,653,243 | 4 visitors at 94 | 4 visitors at 94 |
| 270,215,977,642,229,755 | 4 visitors at 94 | **5 visitors at 94** |
| 558,446,353,793,941,499 | 4 visitors at 94 | 1 visitor at 0 |

A visitor can take any number of halvings. The allowance compares its odd steps with the original's odd steps up to their meeting. A clock at zero means the visitor reaches the original start itself.

The first two starts differ by exactly 2⁵⁹. They agree on **59 low binary digits**, and they agree that step 94 is first. Those facts still leave the visitor count open when one extra odd move is allowed.

In the middle row, one visitor starts **two below the original** and uses exactly 94 steps. The fifth visitor goes through that same smaller start. It takes 96 steps of its own.

## What the evidence carries

The input family is n = 8^k u − 5 for k ≥ 10 and 9^k u ≡ 15 modulo 16. For k ≥ 18 and remainder 0 or 1 modulo three, every first meeting at allowance one is at 5k+4. Even the full history of yes-or-no answers and an arbitrarily chosen finite number of low binary digits cannot, in general, tell four visitors from five.

The remainder modulo three does tell them apart. The extra visitor appears exactly at remainder one. This is [a checked open question](proofs/GuestClockProof.lean) under the smaller observation. The same recorded facts already settle the meeting time.

The executable uses only integer formulas. The separate proof checks identification, the exact time and the complete list of starts, steps and odd counts. No MCP is needed.

## Unresolved

The reader handles the first eligible meeting at allowances zero and one. It makes no claim about unrestricted convergence or the full list at higher allowances.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/FOUR-GUESTS.md) · [All clock examples](README.md)
