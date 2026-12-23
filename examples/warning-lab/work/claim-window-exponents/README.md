# The old eighteen

[Try an exponent](index.html) · [Inspect the eight lifts](index.html#lifts) · [The 17–31 gap](index.html#gap) · [Read a giant row](index.html#reader) · [Argument](ARGUMENT.md) · [Lean map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The previous study left an experiment with 720,720 possible remainders. This one proves the restriction and carries it through eight larger periods. The bound applies to all exponents.

## The old answers

Among n labeled runs, every set of up to sixteen changes must have a distinct name. If more changes are possible, they share one overflow warning. A **hit** means the warning costs another bit. This occurs exactly when n > 16 and the number of legal messages is a power of two,

$$ S(n)=\sum_{j=0}^{16}\binom nj=2^b. $$

For any such equality, including the smaller rows, Lean proved

$$ b \bmod 144403552893600 \in \{0,1,\ldots,16,32\}. $$

The modulus is the least common multiple of the integers from 1 through 32. All eighteen remainders really occur in the integer equation. Rows 0 through 16 allow every subset, so their counts are 2⁰ through 2¹⁶. They have no overflow. **Row 33** is the first actual hit, with exponent 32.

At any later hit the exponent would have to reach at least one full period. That forces the number of runs itself to need at least **9,025,222,055,853 bits**. Writing n as an ordinary unsigned binary integer would take at least **1,128,152,756,982 bytes**. This is a size theorem. The proof never constructs such a row.

## What happened to seventeen?

The earlier study showed that 17 in the exponent would force 14,688. Now it forces the entire period.

If b = 17 × t, then t must be divisible by **8,494,326,640,800**. Ten different primes divide that number. The same ten-prime lower bound applies to every multiplier from 17 through 31, and four multipliers actually require eleven. This closes every family b = a × pᵉ in that gap, with no cutoff on the prime or the exponent e.

## How can a small reader recover the answer?

We test the proposed equality modulo primes above sixteen where powers of two repeat after the displayed period. A passing record must agree at every one of those primes. The same row is used throughout.

| If the reader receives a remainder of… | Least positive modulus that identifies the exponent class |
| --- | ---: |
| Proposed exponent b | 33 |
| Legal count S(n) | 37 |
| Run number n | 37 |
| Both n and S(n), using the same modulus | 37 |

Try **7, 17 and 18** in the reader. All three run-number remainders point to exponent class 7. As an exact integer, S(17) = 131,071, one message short of 2¹⁷. The class tells us what an equal power would need to look like. It cannot grant equality.

The minima concern records that pass the prime checks. For every fixed number of low binary digits there are arbitrarily late, incorrect records that agree on those digits in both n and S(n), yet require different labels. The [construction](JointReader.lean) proves that obstruction. The claim about actual hits is the sufficient direction.

## Unresolved

The only known hit at sixteen remains 33. A later hit could repeat an old exponent class. The results give a lower bound on the size of a later row. They give no upper stopping rule and leave the full classification open.
