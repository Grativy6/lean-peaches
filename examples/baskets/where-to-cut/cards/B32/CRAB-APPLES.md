# B32 · One shared term

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-shared-term/MAP.md) · [Record](../../results/rows32.json)

## Can a common price eliminate a middle answer?

Dedicated profiles through 4 quotes and 2 blanks, plus 3 blanks through 3 quotes. All hidden blocks to 4 quotes and 2 rows. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Enumerate full sheets for one representative per profile. Test independent flags, then common flags. Inspect mixed blocks. |
| [Rust](../../../one-shared-term/rust/compare.rs) | Compute the spectra from the public numbers. Locate a universal hidden mismatch or the first mixed line. |

**Shared inputs** · The agreement constraint concerns the comparison flag. Both use the same canonical profile examples.

**Match** · 418 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Three dedicated misses and a single hidden line permit costs 1, 2, 3 independently. Sharing the flag leaves 1 and 3.

Changing reply 25 in memory must identify its position. The original answer is `conflict 1,2,3 1,3 different`.

**Boundary** · A common supplier does not by itself justify a shared comparison flag.

Find SpectrumLaw in the [paired statements](../../../one-shared-term/common/CommonTerms.terms).

[Original replay](../../results/original32.txt) · [Earlier check](../../../one-shared-term/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 32`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`54aa358abfae8f86a4eed804a15a9b6862f0a28ef612bae6e76b436d3da7850e`
