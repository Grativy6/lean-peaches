# B12 · The third explanation

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Proof map](../../MAP.md) · [Original](../../../three-explanations/MAP.md)

## Which groupings can a conversation produce?

Every partition of the 27 clear cells into rectangles of size at least three. Both roles fixed. Count a cut and its reverse once.

| Reader | How it works |
| --- | --- |
| [Python](../../atlas.py) | Enumerate all clear rectangles. Cover the least-supported free cell first. Minimize depth over valid splits. |
| [Rust](../../partition.rs) | Place the eight complementary cells first. Connect rows or columns forced to remain together. Try depth caps. |

**Shared inputs** · Ordered three-term inputs, exact decisions and three distinct pairs per clear transcript. Both readers use the same encoding.

**Match** · 64 partitions · 7 symmetry families. 18 need six answers · 12 need seven · 34 cannot start.

Each line begins with eight rectangle labels. In each four-digit hexadecimal label the first two digits encode the supplier set and the next two the buyer set. Bit i selects list i. The final fields give depth (99 for impossible), worst complementary count after the best two bits, first equivalent partition under the declared symmetries, and first useful split. A dash means no split. Both readers keep the supplier and buyer ordered in the main count.

Swap the depths on partitions 1 and 47. A totals-only test is blind to this. The ordered comparison rejects the first row.

**Scope** · The counts classify groupings of clear cases. Many different trees can give one grouping. The sharp overall minimum is also proved.

From the six-questions folder, use `python3 -B compare.py`. [Execution record](../../results/readers.txt).

SHA-256 `96daf59868c3549bc79466d66cccdbc17cc09ae439c2a1825dce6c91b52cf110`
