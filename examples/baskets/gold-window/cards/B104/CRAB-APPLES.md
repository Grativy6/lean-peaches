# B104 · The empty seventeen

[Try the desk](../../index.html#B104) · [Argument](../../ARGUMENT.md) · [Map](../../MAP.md) · [Print](CRAB-APPLES.pdf) · [Editable](CRAB-APPLES.html)

## Can an integer label have no lattice points at all?

All shells 1 to 20,736. Include every representative in the reference sector.

[Python](../../shells.py) · Enumerate the signed lattice, turn each packet, compare with a divisor sum.

[Rust](../../shells.rs) · Solve an integer discriminant and compare with prime-exponent counts.

Shared inputs · Q(a,b) = a² + ab + b². One sector has a positive and b nonnegative.

Match · A positive shell is made of six-point packets. A remainder of two modulo three rules out the shell. At 3, 7, 17, 21, 28, 49, 91 the counts are 6, 12, 0, 12, 12, 18, 24.

16 requests · 12 rejections · two orders at two compiler settings.

The full prime-count formula is inherited mathematics. The large census is a finite check.

The control trades bytes 0 and 4 in reply 0, counting from zero. Both locations must be caught.

Run `python3 -B shells.py B104 --check` to compare the [ordered record](../../results/B104.json).

54e4b4fe180eacc46e16d685b779aa3e52cdc6c1d9bbaf6a232601c807fccb34
