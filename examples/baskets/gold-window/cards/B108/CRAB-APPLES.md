# B108 · The two invisible radii

[Try the desk](../../index.html#B108) · [Argument](../../ARGUMENT.md) · [Map](../../MAP.md) · [Print](CRAB-APPLES.pdf) · [Editable](CRAB-APPLES.html)

## Can every direction match while the two radii differ?

Ten scales, all 65,535 positive 16-bit indices, with normalized directions retained.

[Python](../../fusion.py) · Reduce every positive-sector vector by its greatest common divisor.

[Rust](../../fusion.rs) · Compute a 17-bit cyclic slope address per direction and sort the messages.

Shared inputs · Keep orientation and every direction. Discard the drawn radius.

Match · At scale 1,000 the first full match is 3,025 and 20,736. Radii 55 and 144 give the same six directions, spoke 3 and −317. The cyclic direction code for all positive 16-bit indices needs 17 bits.

22 requests · 12 rejections · two orders at two compiler settings.

17 is minimal for the specified floor-based tag. It is not a bound for every possible encoding.

The control trades bytes 12096 and 82940 in reply 8, counting from zero. Both locations must be caught.

Run `python3 -B fusion.py B108 --check` to compare the [ordered record](../../results/B108.json).

ff283046abf716be0a9bef2507b25bfc124679af54f2572dc2d47be7995c8bfd
