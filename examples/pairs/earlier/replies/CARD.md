# Crab Apples · The same changes

[Try it](index.html) · [Argument](ARGUMENT.md) · [Proof map](MAP.md) · [Editable comparison](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline in Room A for Chris Pang. This supplement uses #153 and a label-count argument from #155. A reply has a nonnegative gross value. Reading it costs a constant c. Any prefix, including the empty prefix, is a possible stop. The constructions have no gross gains past the end, so with positive cost a later stop cannot be better.

### Independent calculations

[Python](check.py) exchanges actual replies. It recomputes all prefix totals and keeps every optimal stopping position. On the main family it checks the full unordered stock, uniqueness of both winners, all score changes and the decoding formula. [Rust](reader.rs) never swaps the list. At stopping boundary i it replaces the current net score by the sum of its two neighbors minus its previous value. The second update reads the already changed profile. For the constructed families it predicts the price, inventory totals and best values directly.

Both readers use the same scoring rule, grid, examples and encoding. The Rust predictions for the constructive families are derived from the same argument as the proofs. The programs were written in one room. An implementation comparison does not independently establish that an integer preference model describes a particular person.

### Read the comparison

[Output rows](results/rows.txt) · [Run log](results/Comparison.txt) · [Digests](inputs.json) · [Reader](compare.py). Numeric tuples sorted by integer value, one ASCII space between fields and LF after each row. The first five fields uniquely identify a case. A swap at boundary i exchanges the replies numbered i and i+1 starting at one.

* **0** · `0 n branch 0 0 cut a b X Y total`. For n=3…130, both original branches. Cut names the changed boundary, a and b are the old and new best stops, X and Y the corresponding best values. Total is the gross inventory sum. The original public theorem uses branch zero.
* **1** · `1 word 2 5 0 oldMask newMask X Y d h W`. Every list of six gross values 0…6 at cost 3. The first reply is the low digit of word in base 7. A mask has bit t exactly when stopping after t replies maximizes the score. Boundary 2 loses d, boundary 5 gains h, W=Y−X. Signed changes are retained even when a nominal drop is negative. The strict two-to-five test applies to 828 of these 117,649 rows.
* **2** · `2 word i j reverse oldMask newMask X Y d h W`. All three-reply lists of gross values 0…8 at cost 4, encoded in base 9. Both assignments of the boundaries 1 and 2 and both edit orders. Reverse 0 applies i then j. Reverse 1 applies j then i. Of the 128 rows where i and j are the respective strict winners, 12 have d,h≥2 and violate the separated inequality.
* **3** · `3 d h W 0 cost length total X Y label count`. All 2≤d,h≤40 and every integer strictly between −floor(d/2) and floor(h/2). Each family uses one common inventory. There are 29,679 demonstrations. Label recovers W under this promise, and count is the exact number of possible W values.
* **4** · `4 d h W 0 cost total X Y`. All 1≤d,h≤24, every integer W satisfying −d<2W<h. These are the reverse-order overlapping examples. This construction makes no common-inventory promise across W.

Both Rust optimization levels must match all 157,412 rows and a changed result must fail. The separate check on gross values 6,1,7 at cost 4 keeps both old optima. Choosing the first one can make a tie look like a strict loss.

## Unresolved

These are constructed and bounded inputs. The general bounds and message price are in [the formal map](MAP.md). The all-inventory classification for an externally supplied stock of replies is a separate question.
