# Which reader ran?

[Open the offline inspector](index.html) · [Print one page](example.pdf) · [Proof and assumptions](ARGUMENT.md) · [Verification map](MAP.md)

A worksheet starts at 2 × 7 − 10 = 4. Increase 10 to 11. Every reader gives 3. **Which reader performed this edit?**

Six builds from three actual Git revisions produced four different executable files. All six returned exactly the same 5,800-byte JSON edit receipt. They also returned an identical 435-byte state report on a different request. Each report names a real historical checkpoint. The two names together still leave all six builds possible.

## Try it

1. Leave the scene on the release build of 93698838. Select **Observe this invocation**. One main file is known. Two source revisions still fit.
2. Switch to the release build of eefab29b. The file stays exactly the same. Select **Include the build record** to separate the histories.
3. Compare the release build of 93698838 with **Old result only**. The first two evidence levels agree. The third level assumes someone saw what happened this time. A missing log by itself would leave the question open.
4. Inspect **Error control** for the old and new revisions. The original service gives a different path to its help file. That is a new experiment. It does not identify the process that produced yesterday’s receipt.

## The rule we proved

Within a declared set of histories, evidence earns an answer precisely when it fits **at least one** history and all the histories it fits agree on the answer. A method can answer every reachable case exactly when different answers never produce the same visible evidence.

For an observer who also sees the receipt and can tell the answers apart, count the largest number of distinct answers that remain possible behind any one receipt. That is the minimum number of labels. A fixed-width code needs the smallest number of bits that can name that many labels.

| Question in the measured six-build scope | Distinct possibilities behind a successful receipt | Minimum extra bits |
| --- | ---: | ---: |
| Which main executable file? | 4 | 2 |
| Which Git revision supplied the source? | 3 | 2 |
| Which revision and Cargo profile? | 6 | 3 |
| Which revision, given a trusted file observation? | 1 or 2 | 0 or 1 |
| Which main file, allowing a copy with no new run? | 5 including no run | 3 |

These are information costs with a shared catalog. They exclude the cost of reliably obtaining, conveying and trusting the observation. **No number of bits computed from identical file bytes alone distinguishes the two later commits.**

## What would I ask a reviewer for?

A record of the specific invocation, made by an observer the reviewer accepts, connecting the exact request and operation, the main executable actually used, and the answer and exit status of that same run. To name a source revision as well, connect that invocation to the particular build and its recorded inputs. A reference to an older checkpoint still has its own value as history. Keep it labeled separately.

The runs and captures are a local experiment on Dust. The copy and unlisted-file controls are modeled examples. [How to replay and what was checked](MAP.md).

## Unresolved

[What evidence should travel between organizations?](NEXT.md)
