# When 137 and 225 look the same

The number here is an **index** into one of our longest-running
Collatz examples. The start is 236,201 + 4,478,976 times the index.

[Run the little reader](ThirdTrit.lean) with plain Lean 4. It has no
imports, needs no network and writes no records.

```sh
lean --run ThirdTrit.lean
lean --run ThirdTrit.lean 137 19
lean --run ThirdTrit.lean 225 19
lean --run ThirdTrit.lean 137 29
```

## Two readings at shortcut 19

| Index | Odd steps | Remainder on division by 9 | Remainder on division by 27 | Minimum odd steps here |
| ---: | ---: | ---: | ---: | ---: |
| 137 | 12 | 2 | 11 | 12 |
| 225 | 12 | 2 | 20 | 13 |

Suppose the only message you receive is **12 odd steps, remainder 2
modulo 9**. Can you tell if the score passed this checkpoint test?
Either row could have sent it. The answers differ.

One bit fixes that. For every row reading 2 modulo 9 at shortcut 19,
the next remainder is 2, 11 or 20 modulo 27. The minimum is 12 in the
first two cases and 13 in the last one. Keeping the answer to **“Is
the remainder 20?”** is enough to decide this one comparison.

## What changed on the path?

At index 225 the value x after 19 shortcuts is 1,021,758,293. Knowing
the remainder is 20 makes (8x − 7)/9 a checkpoint. Here it is smaller
than the original start. These are ordinary Collatz steps.

```text
1,008,005,801  ── 31 steps ──┐
                             ├── 1,021,758,293
  908,229,593  ──  5 steps ──┘
```

Index 137 still passes. Keep looking. At shortcut 29 the value
49,219,438 has remainder 4 modulo 9. Now (4x − 1)/3 works.

```text
  613,855,913  ── 45 steps ──┐
                             ├── 49,219,438
   65,625,917  ──  3 steps ──┘
```

**Ten more shortcuts changed what we could show for 137.** It means neither formula
in this reader supplied a checked smaller partner at the chosen step.
Other ways of finding a partner remain available. The two meetings
settle the smaller-partner question. The eventual fate of a shared
path is a separate question.

The [proof](proofs/ThirdTritProof.lean) uses the Lean PEACHES
[layer](../../CleanPeaches/Translation/Permits.lean)
to check the ambiguity, the one-bit repair, and every positive result
the reader can print. The [proof replay](README.md#optional-proof-replay)
pins the Collatz source and checks the clients. The two displayed
meetings extend to infinite families there. The example runs independently of the proof replay.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/WHOLE-ADDRESSES.md) · [All clock examples](README.md)
