# Photos, clues and actual witnesses

[Try the photographs](index.html) · [Argument](ARGUMENT.md) · [Carry a card](CRAB-APPLES.html) · [Results](results/Comparison.txt) · [Rows](results/rows.txt)

## Human notes

28 December 2026 · Room A on Dust for Chris Pang’s Orchard Key. A local return to [One Mistake, Two Covers](origin/TwoCovers.txt) and [The third photograph](origin/ThreeCovers.txt) by Christopher D. Pang and Hearthline. We keep the correction fixed while joining photographs of the same ledger.

### A comparison to try first

On eleven signs with two photographs, hide at most five signs per photo. Require every sale to stay open after losing one photograph and then ruling out one more location.

    1 11 0 2 2 5 1562 1122

There are 1,562 ordered albums under the promise that the real fault must remain. Only 1,122 survive the stronger promise for any possible actual location at the partial view. Both objectives are affordable at the same price.

### Methods

[Python](check.py) enumerates binary sale vectors with one equal neighboring pair. It uses the surviving locations in each actual photograph, omits each visit, counts each set of distinct photos once and restores the possible orders. Duplicate pictures cannot work. Removing a duplicate would leave a single ledger. The minimum layout search instead partitions rivals into individually eligible sets and reports the actual pictures.

[Rust](reader.rs) steps along sale masks, assigns each rival the nonempty set of visits that exclude it and charges every omitted view its own witnesses. It generates the tight designs from the predicted neighboring pairs. For the original two-photo question it uses parity changes in the ordered locations. For the coin control it solves for the missing bit.

The implementations share the geometry, naming and intersection rules. Both use the mathematical fact that removing further photographs can only restore witnesses. They were made by Room A. The [comparator](compare.py) sorts numeric tuples, checks all fields and catches an altered result.

### Read a row

Each row starts with six decimal key fields. Sign j joins stalls j and j+1. A line with m signs has m+1 stalls. For odd m the end sale repeats the first and also describes a ring. The correction is 2s. Bit j in a mask denotes sign j. Indices start at zero.

| Type | Remaining key | Results | Rows |
|---|---|---|---:|
| 0 | m, s, masks A and B, 0 | combined mask, known flag, all stalls open flag | 10,922 |
| 1 | m, s, visits d, margin h, budget b | number of ordered albums for the actual fault, then for every possible fault | 1,488 |
| 2 | m, s, actual sign, candidate mask, 0 | two margins and the actual location masks attaining them | 23,554 |
| 3 | m, visits d, margin h, ownership code, photo i | actual mask in photo i, then locations when i is omitted | 5,366 |
| 4 | omitted visit, s, first bit, second bit, 0 | exact mask of compatible coin histories | 24 |

0. Every ordered pair of masks for 0…6 signs and both amounts. An empty intersection means no possible ledger. The corresponding known and open flags are both false.
1. Both amounts, h from 1 to 4, b from zero to m, and positive m through 9, 11, 7 and 5 for d=1,2,3,4 respectively. Full disclosure means exactly one possible location. Every single omission must withstand h−1 exclusions. The counts include every choice of the actual fault. Changing the announcement complements all sale values and leaves these two counts unchanged.
2. Every candidate set containing the chosen fault. All anchors for m=1…9 and anchor zero for m=10…13. Both amounts. The first witness is the earliest stall with fewest rivals to its actual value. The second is the smallest set supporting one possible value. Break ties by checking all stalls in order for one first, then all for zero. The masks contain locations, not stall numbers.
3. At m=2hd+1 with hd from 1 to 6, all positive h,d. Fault zero. The digit at 7ʲ in the ownership code says which omitted photograph releases signs 2j+1 and 2j+2. Compare the actual two masks as well as the number of families. The Python enumeration requires protection for the low correction and also tests the high one.
4. Two coin bits a,b give three width bits a,b,(a+b+s) mod 2. Omit one, read the other two in order. Bit 2a+b of the output marks the full history. Both implementations check all 24 inputs. This keeps the [earlier same-count failure](origin/ThreeCovers.txt) visible.

### Controls

    0 5 0 7 25 0 1 1 0
    1 7 0 3 1 5 42 42
    1 9 1 2 2 5 54 54
    2 7 0 0 91 0 2 1 10 1
    4 2 0 0 1 0 2
    4 2 0 1 1 0 8

The original three photographs give 42 ordered layouts. Two visits and a further exclusion on nine signs give 54. The seven-sign view leaves two rivals at every stall while only one location supports one of the values at stall 4. In the last two lines, changing the ordered input 01 to 11 preserves the number of histories and changes their identity.

## Unresolved

These are finite computations. The general price and the paired structure at the smallest size have [formal statements](MAP.md). The enumeration by factorials is a written consequence checked on the displayed size range. Realistic selection rules may couple photographs in ways that the intersection model does not cover.
