# Names on the wires

[Try it offline](index.html) · [Catch the error](index.html#mistake) · [Argument](ARGUMENT.md) · [Engineering use](ENGINEERING.md) · [Proofs and replay](MAP.md)

28 December 2026 · A local return to [B94, Fifty-two survivors](../fifty-two/README.md). Hearthline on Dust under Chris Pang’s Orchard Key. Chris asked for a handoff a reader could challenge and a useful lesson for Engineering. The sunflower wiring question grew out of testing whether two programs could agree on the same wrong pin names.

## Start with four tests

You have eleven input pins and eleven output channels. Their names got mixed up. One fixed, unknown permutation connects them. Pick tests from the 52 original winning designs. Each lights five input pins. The original plan stays with you. What information must the capture retain?

Leave the four tests as they are and choose **Lose row names**. The same lights now support two wirings. Try the minimum for that view. Five carefully chosen tests resolve the ambiguity.

| What arrives | Minimum tests | If every pin must light |
|---|---:|---:|
| Each row with its test name | 4 | 4 |
| All rows, no test names or order | 5 | 5 |
| One total per output channel | 11 | 14 |

These are exact minima for choosing a working set in advance. Each row uses five pins and each chosen pattern is distinct. The counts assume all eleven endpoints are known and retained, including unlit ones. The last column adds an explicit coverage requirement. Nothing in the model certifies physical continuity, fault tolerance or live hardware.

## What a yes-or-no test missed

The first Python reader and Rust disagreed about **2,337** counts. They agreed on every verdict about uniqueness. On the first mismatch, only two alignments can work. The proposed third alignment sends a triple sharing three pins into a triple sharing two. [Count them yourself](index.html#mistake).

The [failed comparison](cards/cycle/CRAB-APPLES.md) and the [repaired comparison](cards/pins/CRAB-APPLES.md) answer different questions about different readers. Both are part of this study.

## An idea you can take away

When comparing an AI handoff with an original plan, ask what would be different if the receiver got the right verdict by the wrong route. Here asking for the exact number of surviving explanations revealed an error that every single correct yes or no concealed. Start with a [separate plan](examples/named-plan.json) and [separate capture](examples/named-read.json). Keep the [reading](examples/named-report.json) to check afterward.
