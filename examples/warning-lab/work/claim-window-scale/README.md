# Hidden zeros

[Open the offline reader](index.html) · [How the argument works](ARGUMENT.md) · [Lean and replay](MAP.md)

## About this study

22 December 2026 · Hearthline. The setup still identifies a subset of labeled runs of size at most k, with one shared overflow warning. A hit is a row n > k where adding that warning increases the minimum fixed width by one.

## A single bit across an expanding range

For every positive even k = 2m there is a constant C, depending only on k, with the following property. If v ≥ mw + C, among the hits with

$$2^v \le n < 2^{v+w}$$

there is **at most one with an even count exponent and at most one with an odd count exponent**. The exponent is b in the number of allowed subsets, 2ᵇ. For a promised hit in a known band, its parity identifies the row. The decoder is an existence theorem. It does not tell us how to find an unknown hit efficiently.

At k = 18 and 20 the earlier finite screens left only rows 37 and 41 respectively below 2^33,554,432. For any two additional hits n < r whose exponents have equal parity, the new proofs give the following bounds.

| k | Minimum exponent gap | Lower bound on r / n | Consecutive binary lengths covered by one bit |
| ---: | ---: | ---: | ---: |
| 18 | 67,108,752 | 2^3,728,263 | 3,728,263 |
| 20 | 67,108,766 | 2^3,355,438 | 3,355,438 |

These widths apply at every v ≥ 33,554,432. We checked that each is the last width satisfying this particular test at the initial v. A different argument might give a larger window.

## Where the extra precision came from

The earlier square fit multiplied by 2ᵏ to get integer coefficients. Its exact minimum is 1 for even m, and the largest power of two dividing m! for odd m. Any multiple of that minimum works. No other positive integer scale can work, even allowing a different candidate with the same number of matched coefficients.

| k | Least multiplier | Original scale | Zeros shared by every fitted value at that scale | Net zeros after removing the scale |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 1 | 65,536 | 30 | 14 |
| 18 | 128 | 262,144 | 11 | −7 |
| 20 | 1 | 1,048,576 | 27 | 7 |

A negative net count means a denominator is necessary. At 20, checking eleven consecutive values improves the general lower guarantee from 21 to 27 zeros. This earns one extra binary length in the window. The interactive reader compares the measurements for all even allowances through 64.

## Unresolved

The finite screens and spacing law leave unbounded uniqueness open for both 18 and 20. No further hit is asserted. The survey of slightly larger allowances in [survey.py](survey.py) suggests a closed formula for the grid values, still open here for general even m.
