# How many replies if we wait only twice? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Rounds](Rounds.lean)

**Checks and data**　[check.py](check.py) · [plan.py](plan.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What ran

- [The recurrence](capacity.md) is a hand proof for arbitrary total, cutoff and at most three rounds. [plan.py](plan.py) constructs the actual pressure and turn proposals. A shortened branch can skip a padded batch when it has no distinguishing question. Queries always retain their original inputs.
- [check.py](check.py) directly explores the decision tree, using the actual minimum of the two possible bounds in each coordinate. The sweep of all **160,801** total-cutoff pairs in 0 through 400 found 80,601 trivial pairs and checked all 80,200 remaining pairs across 10,301 distinct shapes. It tested 10,766,900 original splits per horizon and all three horizons. These counts are transcribed from the completed sweep. Runtime was about three minutes on one CPU. Run `--all` to repeat it.
- An additional independent minimax search on the 105 pairs with total at most 13 and cutoff from 0 through that total enumerated 4,967 partitions across the cases. It builds queries directly from the minimum formula and compares their optimal worst branches with the recurrence. [Examples and search log](../../EVIDENCE.md) · Source and dependency hashes
- [Rounds.lean](Rounds.lean) uses the earlier [PriceAfter](../later-bounds/PriceAfter.lean) definitions and a separate three-round construction. Both decoders are kernel-checked on every original split. The file proves the subsequent answers agree for arbitrary proposed limits, the balanced-cut lemma and arithmetic lower bounds under the stated word-count hypotheses. It does not formalize the general recurrence.
- [Replay](../../replay.py) · [Driver](../../replay.py). Both modules passed Lean 4.33.1 with warnings as errors, Leanchecker and Lean4Lean. The eight new named results use at most the three standard axioms. The driver shares the pinned inputs of [the earlier replay](../../replay.py).
