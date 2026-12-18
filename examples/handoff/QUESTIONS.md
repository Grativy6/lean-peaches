# Which question was asked?

[Chapter](README.md) · [Experiment in CLEAN](https://github.com/Grativy6/clean-peaches#which-question-was-asked) · [Lean prices](QuestionCost.lean) · [Replay](MAP.md)

**One reliably delivered bit suffices.** There are two agreed questions. If the label is also vulnerable, the price depends on what the next room has to do.

| What the receiver must recover in every case | Minimum appended bits if each bit can be the single fault |
| --- | ---: |
| All distances within every report | 1 |
| The exact original eight readings, including Q | 2 |
| Which eighth question was asked | 3 |
| The question, geometry and original eight readings together | 3 |

Keep the eight ordinary distances unchanged. The annotation has a fixed number of extra binary positions. One reading may be replaced by an arbitrary real, **or** one label bit may flip, or the packet can arrive intact. The two failures cannot occur together. The receiver knows the positions, the common protocol definitions and this error bound. A whole header that can be overwritten in one event would be a different channel.

## The two questions

Both rooms use the first seven labeled measurements of the [previous experiment](EIGHT.md). The Porch's longer design has four moving pairs and four parked pairs for Q. Dust uses all eight. With one unmatched A, both use 17 marks. The formulas extend to every fixed balance. The first six squares are the labeled squared distances AB, AC, AD, BC, BD, CD between the four pair sums.

| Selector | Eighth comparison | Allocation difference | Q² on the earlier crooked tetrahedron |
| --- | --- | --- | ---: |
| 0 · Porch | ABBD against CCCC, plus the same four A pairs on both sides | $(1,2,-4,1)$ | 186 |
| 1 · Dust | One A and seven B against three C and five D | $(1,7,-3,-5)$ | 597 |

Beneath both designs is the same labeled distance table. If $w$ is the difference in allocations, the squared measurement is $-\sum_{i<j}w_iw_j x_{ij}$. The table gives the geometry up to distances. It does not identify the individual signed marks or relative positions across different reports.

## The three examples that set the prices

The displayed packets contain **squares**, in the order AB, AC, AD, BC, BD, CD, P, Q. Lean uses ordinary distances. Take the nonnegative square root of each entry to obtain the corresponding transmitted value.

### 1 · Rival repairs

Suppose the receiver sees

$$
(22,64,17,54,7,47,71,797).
$$

- The Porch decoder restores AB² from 22 to 24.
- The Dust decoder leaves AB² at 22 and restores P² from 71 to 73.

Both explanations cost exactly one change. They correspond to distinct, noncollapsed Euclidean geometries. For the Porch take D at the origin and A, B, C mutually orthogonal with squared lengths 17, 7 and 47. For Dust keep the same squared lengths but give A and B inner product 1. The squared distance AB then drops by two. The [Lean examples](TwoStories.lean) realize them with the existing cut-coordinate construction.

This proves that **zero** extra bits cannot guarantee the correct geometry. One vulnerable selector bit suffices. Decode using it. If the bit was right, the original decoder handles the one possible reading error. If it flipped, every number arrived intact. The selected decoder sees at most a change to Q because the first seven agree. It recovers the correct geometry either way. **Do not use that argument to overwrite the original Q.**

### 2 · Same geometry

Keep the Porch geometry from case 1. Its true last square is 797 under the Porch question and 783 under the Dust question. Now receive the Dust readings with a single label bit saying Porch. Perhaps Q changed, or perhaps only the label bit flipped. The two original numerical packets differ. Every possible one-bit annotation suffers this ambiguity for some input, since one bit can be changed to any other bit.

Two bits suffice. Send 00 or 11. When they agree, decode using that label. When they split, the only fault was in the label and the original eight numbers are already in hand.

**If the two true Q values are guaranteed to differ**, two bits also identify the question. Reconstruct the numerical packet and compare its last value with both predictions. [Separated.lean](Separated.lean) proves two is sharp on that restricted domain.

### 3 · Identical answers

Take perpendicular A, B and C of squared lengths 17, 7 and 45, with D at the origin. Both clean packets are

$$
(24,62,17,52,7,45,69,765).
$$

The last square is $17+4\cdot7+16\cdot45=17+49\cdot7+9\cdot45=765$. Knowing the entire geometry still cannot tell us which question was asked. Even a clean number can have two different meanings.

For tags of length at most two, some string is within one flip of both tags. With two bits take the first from one tag and the second from the other. Even an annotation that depends on the geometry cannot avoid that collision. Three bits work by sending 000 or 111 and using majority vote. The correct decoder then restores all the readings. Comparing the reconstructed packet against the incoming one locates any change, including a check or a tag bit.

## What can travel without the label?

Go back to case 1 with no label. There are exactly two possible underlying distance tables. Each is realized, and each known-question decoder forces a unique table under the one-change promise. A claim depending on the table has a definite answer precisely when **both tables give it the same answer**. That is the statement of `forced_iff`.

| Claim | Porch | Dust | What the receiver can say |
| --- | --- | --- | --- |
| AC² | 64 | 64 | 64 |
| AB² ≤ 21 | False | False | False |
| AB² ≤ 23 | False | True | Unresolved |
| AB² ≤ 24 | True | True | True |

The difference between the two predicted squared distances is exactly $-2w_Aw_B$. A comparison is settled if A or B has the same pair count in both allocations. In the 17-mark report this leaves **4,422 settled** and **9,108 ambiguous** comparisons out of 13,530. Holding A fixed gives 2,376 comparisons. B gives another 2,376 and 330 belong to both groups.

### A handoff rule worth trying

Keep the received record. Record proposed repairs separately with the question each assumes. Ask which conclusion is actually needed. If every admissible history gives the same answer, pass along that answer with its scope. If the answers disagree, keep the alternatives and request the missing distinction before relying on it.

For instance, if a policy requires a documented yes, an ambiguous record can leave that requirement unsatisfied. The receiver can pause without attributing a refusal to anybody. This is a design choice about action. Lean proves the information boundary. It does not establish consent, authorship, authority, or an obligation to act. Three copies of a mistaken label faithfully protect the mistake.

## Unresolved

A measurement error and an incorrectly recorded question at the source are different failures. This study assumes the sender labels the question it actually used. What independent observation could expose an incorrect initial label when both questions return the same number?
