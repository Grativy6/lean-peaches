# What can a final score hide?

[Standalone Lean reader](EarlierScore.lean) · [Reader proof](proofs/EarlierScoreProof.lean) · [proof replay](README.md#optional-proof-replay)

Suppose a colleague sends a receipt with a final score of 20. Can you tell whether the score ever fell below the requirement along the way?

## Try it

From this folder with Lean 4.33.1, run `lean --run EarlierScore.lean`. The examples use no extra packages. The two optional arguments are an index and the number of extra binary digits, from zero through 352.

```sh
lean --run EarlierScore.lean 1339236 24
lean --run EarlierScore.lean 3436388 24
lean --run EarlierScore.lean 3130427236 33
```

The index t specifies the start 236201 + 4478976t. Each shortcut halves an even input or applies 3n+1 and halves the result at an odd input. The score counts the odd inputs. The reader checks every score from shortcut 11 through 11 plus the number of extra digits.

| Index | At 33 | At 34 | At 35 |
| ---: | ---: | ---: | ---: |
| 1,339,236 | 19 | **19** | 20 |
| 3,436,388 | 20 | 20 | 20 |
| Minimum | 19 | **20** | 20 |

The two indices differ in one bit. They agree in the lowest 21 positions, have the same original address, and finish with the same score. The first crosses below the minimum at 34. The second clears every score requirement through 35.

A low score proves a visit to 1 or a meeting with a smaller checkpoint. Passing the tests leaves the question open. The original receipt supports neither a yes nor a no to the earlier-crossing question. This is the [checked OpenAt example](proofs/EarlierScoreProof.lean). One added bit recording whether a crossing occurred settles that question. The actual reader also keeps the first crossing time.

## A different way out

At index 3,130,427,236 the score test passes through shortcut 44. A separate calculation finds a smaller checkpoint on the same orbit.

| Start | Ordinary steps | Shared value |
| ---: | ---: | ---: |
| 14,021,108,460,026,537 | 69 | 4,051,773,483,960,928 |
| 2,105,541,060,018,173 | 43 | 4,051,773,483,960,928 |

The 33-bit rule covers every index with these same 33 low bits. The reader still reports that the scores passed. Each conclusion keeps its own basis.

## Unresolved

The reader answers questions about these two tests. A positive handoff does not by itself certify convergence of both starting numbers. No identities, permissions or stamps are needed to replay it locally.

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/PREFIXES.md) · [All clock examples](README.md)
