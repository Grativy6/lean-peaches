# How much can one change reveal? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Capacity](Capacity.lean)

**Checks and data**　[count.py](count.py) · [lines.py](lines.py) · [readback.py](readback.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

| Item | Scope |
|---|---|
| [Finite example](finite.md) | [Constructor](lines.py) and [independent reader](readback.py) with [results](../../EVIDENCE.md). All 870 logs in five small cases. Across 30 configurations, 69,760 old-report checks, 1,048 decodes, 104,966 path queries and 144 comparisons with the [earlier affine clock implementation](../scope-change/reader.py). |
| [Counting proof](bound.md) | [Capacity.lean](Capacity.lean) proves the finite weighted graph bound in §2. [Two checkers](../../replay.py) on Lean 4.33.1 replayed 49 declarations in this module, with standard axioms or none for the 12 reported lemmas. The partition, entropy and limit steps, and the general families, are hand arguments. |
| [Independent counts](count.py) | [Output](../../EVIDENCE.md). All admissible high-pair graphs through seven vertices. Exact integer comparisons on 8,317 compatible two-position row families with a specified nonempty support and 1,000 weighted samples. Counts of words by changes through length seven. |
| [Turn map](try.html) | [Chrome check](../../EVIDENCE.md), [output](../../EVIDENCE.md). Light at 320 pixels and dark at 825, both sizes and all three position types. The wider pass also evaluated every supplier choice at every displayed position with all other variable turns maximally supplied, 19 small and 23,276 large combinations. |
| Totals | [Local digest and arithmetic check](../../EVIDENCE.md). The price and the 137-link upper count use integers. The displayed limiting decimals are approximations. |

While testing unrestricted changes, the first implementation supplied only Alice's replacements for the internal turns. The two-name test caught the missing Ben path. A later read also tried to suppress an earlier terminal with permanent support. Terminals have no outgoing edges, so the decoder skips them. The saved results use both corrections.
