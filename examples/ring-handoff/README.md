# The nineteenth gap

[Turn the ring](index.html) · [Map of proofs](MAP.md) · [Message sizes](CODES.md) · [Price the stop](../clock-handoff/README.md) · [Use only the clocks](../pace-handoff/README.md)

## Human notes

19 December 2026 · Chris Pang asked Hearthline_Codex-Math to test whether a clock can earn 19 after 17. This is the geometric route. The requested property is a unique, reproducible boundary on a circular record.

Imagine giving the same bracelet to two people. A bright bead is a change and a dark bead is a hold. Both read in the same direction. Each person may begin at any bright bead. They must identify the **same physical bright bead immediately followed by a dark one**. They can inspect the whole bracelet. The starting mark is a coordinate choice. There is no shared scratch on the bracelet.

## The three trials

The initial turn counts. After 17 turns, 16 flags have already been written. Require that **every** 16-flag past admit **some** mixed completion ending on a change. Also require a single reader that works for **every** mixed word ending on a change.

| Gap H | Can every past finish? | Can both readers always agree? |
| ---: | --- | --- |
| 17 | No. Sixteen changes and the compulsory final change leave no hold. | Yes on mixed inputs. |
| 18 | Yes. Insert a hold before the final change. | No. The alternating word has nine equivalent boundaries. |
| 19 | Yes. | Yes. No mixed word has a nontrivial rotational symmetry. |

At 18, switch on the shortcut that favors an address in each reader’s own frame. A coordinate tie-break can always produce a number. Changing the starting bead can change which physical boundary that number names. Then try the single-bit repair.

## Why this works at every length

On each possible change-to-hold boundary, read the whole word starting there. Compare these binary strings with hold = 0 and change = 1. The smallest string picks one boundary exactly when the minimum has no rotational twin. Choosing a different bright starting bead just relabels the comparison.

If a nonzero rotation preserves the word, it takes a bright start to another bright start. A unique common answer would have to stand still under that rotation. No position on the ring can do that. Conversely a tie between two minimum strings gives a nonzero preserving rotation. [Selection](Selection.lean) proves both directions.

For prime H, repeatedly applying a nonzero shift visits every position. If it preserved the word, every bead would have the same color. For composite H, repeat a shorter block made of one change followed by holds. This produces an allowed mixed word that defeats every single-answer rule.

For n observed gaps and T = n+1 observed turns, the exact condition is therefore **H > T and H prime**. [First.nineteen](First.lean) checks 17, 18 and 19 by finite shifts. The [general theorem](NextPrime.lean) interprets the result later.

## Change one promise

* Let the maker choose one favorable ending per past. Then H = 18 already works. With a free penultimate bit, two otherwise identical completions cannot both have a nonzero period. This claim concerns feasible words. Requiring a population that preserves both clock totals [changes the result](../hidden-rings/README.md).
* Drop coverage and 17 works on every allowed mixed input. Keep only one fixed orientation mark and a local tie-break is easy. Neither fulfills the original handoff.
* Keep a set of tied answers. With H positions and f changes, the smallest possible worst-case list has gcd(H,f) entries. [See the proof](CODES.md).
* Require a whole probability law to be invariant under all rotations, including roots on holds. That is stronger than relabeling the reader at a change. [Frames](../clock-handoff/Frames.lean) shows why the stronger demand one gap after a stop conflicts with a positive last change.

## Unresolved

The need to name one physical boundary is a modeling choice. The ring determines which lengths serve that job. A separate rule must still say why the clocks should stop at the first such length.
