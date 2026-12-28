# B11 · Leave one more pair

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-more-pair/MAP.md)

## Could another pair have said the same thing?

All pairs on 1–8 terms, all 17-term complements, three further requests and eight invalid cases. Test the public wire and private alternatives.

In two terms, supplier 11 and buyer 00 have the same clear wire as supplier 00 and buyer 00. B11 admits two possible worlds, yet both tell the observer the buyer’s complete list.

| Reader | What it did |
|---|---|
| [Python](../../groups.py) | Compare sets, reconstruct the wire, and test that each proposed alternative is different and produces that same clear trace. |
| [Rust](../../../one-more-pair/rust/choice.rs) | Build the path using differences from a reference bit. Construct a private alternative when possible. |

**Shared inputs** · The same input semantics and 17-term complementary pairs as B09, with a different protocol.

**Match** · 218,463 rows agree. 140,912 valid alternatives · one single-term exception.

The digest covers input, public bits, verdict and whether the answer comes alone or with an alternative. Each alternate is checked against the Python set oracle. Private witnesses have a separate digest over n, original masks and alternate masks.

**Boundary** · The private witness must stay out of the public trace. More than one possible pair may still reveal a party’s whole list.

Run from the two-books directory with `python3 -B groups.py 11`. [Original comparison output](../../results/group11.txt).

SHA-256 `b8b947ecedee4b1f77ca878d1563cb0b9a7a1939786a1d836d7019c5967537d3`
