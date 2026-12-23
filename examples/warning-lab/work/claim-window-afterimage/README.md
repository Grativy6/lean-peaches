# Two readings of 968

[Switch between the readings](index.html) · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The starting question concerned a list with two missing entries. The answer uncovered a second problem about what it takes to resume from a count.

## What did the counter forget?

Take a limit of 46 swaps among n labeled runs. Let S be the number of sets of at most 46 swaps. Try to locate n by reading only the low bits of S. At each precision b we count the positions in one period that would give b zero bits.

| Low zeros b | In continuing classes | In temporary classes | Total positions | If the next bit is 0 | If it is 1 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 776 | 192 | **968** | 1,096 | 840 |
| 11 | 968 | 0 | **968** | 1,224 | 712 |

The result 968 can be exact and still leave the next count uncertain. Even knowing that the depth was odd leaves both possibilities.

**Ask one more question about b. Do its last two binary digits differ?** Nine ends in 01. Eleven ends in 11.

With the limit known, the count and this one answer determine the entire future sequence of counts if we keep reading zeros. The same question works for all six limits below, at every depth. One extra bit is necessary in the worst case. Among periodic questions about the depth shared by the six limits, the shortest possible period is four. Only `0110` and its complement `1001` work at that period, starting at depth zero.

The bit recovers the future of the **count**. Saving enough information to reproduce an individual row’s entire future meter trace is a different task. Its fixed-width cost in the stable region is in the last column.

## The last unequal split

| Swaps k | Continuing classes | Last count before stability | Next 0 | Next 1 | First stable depth | Private bits for a row |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 14 | 12 | 124 | 60 | 188 | 12 | 6 |
| 29 | 27 | 1,332 | 308 | 2,356 | 20 | 9 |
| 46 | 44 | 968 | 1,224 | 712 | 12 | 11 |
| 27 | 25 | 4,836 | 8,932 | 740 | 17 | 14 |
| 91 | 89 | 31,568 | 47,952 | 15,184 | 17 | 16 |
| 123 | 121 | 45,860 | 62,244 | 29,476 | 17 | 16 |

At the first stable depth T, every refinement of the T low zeros keeps the same position count, even if later digits are ones. Each additional bit doubles the period. The two child counts therefore sum to twice their parent. Which positions survive can change. At zero depth we use a starting block of length 2^⌊log₂ k⌋.

At 14 swaps the twelve continuing classes settle by six zeros. A thirteenth **region** lingers. Row 138 and every row congruent to it modulo 256 pass eleven zeros and fail the twelfth. There are exactly 64 such positions in the eleven-bit period. That explains the whole drop from 124 to 60.

At 29 swaps, the analogous ending is 4,114 modulo 8,192. Its 1,024 positions disappear together. At 46 the temporary classes are already gone when the final jump happens.

## Unresolved

For the actual overflow warning, the allowed sets plus a single overflow message cost another bit exactly when k < n and S is a power of two. Such a row necessarily passes 2k zeros. Each of the six studies gives an exact list of k − 2 address classes for that test. Passing it can leave a larger odd factor. A classification of the actual warning for all allowances remains open. The four-beat result concerns these six allowances.
