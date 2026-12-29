# Room A · What can fool a meter?

[Numerical field guide](../index.html) · [Study index](../INDEX.md) · [Room A map](MAP.md) · [Check a return](../README.md#replay)

**[Try the 44-label challenge](index.html)**. Two counts agree. One label hides a merger. Compare all 270 settings, then follow one reading back to the numerical results.

28 December 2026 · Christopher D. Pang with Hearthline in Room A. 42 numerical experiments on 130,104 cases. The examples use the first 151 public IDs. Look for what the two readers were both given.

### Six questions about the warning bit

[Try block 17](cards/008/CRAB-APPLES.html) · [Ten](cards/076/CRAB-APPLES.html) · [Eleven](cards/077/CRAB-APPLES.html) · [Twelve](cards/078/CRAB-APPLES.html) · [Thirteen](cards/079/CRAB-APPLES.html) · [Fourteen](cards/080/CRAB-APPLES.html)

Predict the first differing bit before checking the actual cost. At 137 swaps compare multipliers 1 and 33. The shortcut says eight zeros. The scaled counts agree for ten. Move to the actual label spaces at 274, 275, 276 runs. Only the middle row needs a wider warning. The shortcut failed at 18 tested pairs. None of the 729 pairs changed the corresponding three-row flag pattern.

For the next room, replace the 11-bit meter with 12 bits in #079. Only one rival drops out. Find it in the [raw rows](results/079.tsv). Try #080 at 30 runs and delete the empty set from both counts. The two remainders change in opposite directions.

### The first bit that stops a search

[Seventeen swaps](cards/009/CRAB-APPLES.html) · [One outsider](cards/010/CRAB-APPLES.html) · [Gap](cards/081/CRAB-APPLES.html) · [LCM](cards/082/CRAB-APPLES.html) · [Jump](cards/083/CRAB-APPLES.html) · [Trap](cards/084/CRAB-APPLES.html) · [Ladders](cards/085/CRAB-APPLES.html) · [Last bell](cards/086/CRAB-APPLES.html)

For #009 let x be odd, greater than one, and count at row 16x−1. To pass 12 zeros the low 12 bits of x suffice. Adding 4096 to x adds 2¹⁶ to the row. In the binomial shift identity each new term contains C(2¹⁶,j) with 1 ≤ j ≤ 17. Multiplying by j gives 2¹⁶·C(2¹⁶−1,j−1), so every new term has at least 16−4 = 12 zeros. All 16 passing odd residues end in 1 modulo 256. The lift scan therefore misses no candidate through 1,210,369. At 24 zeros the smallest remaining x is 161,793. At 25 it is 1,210,369, outside the ceiling. The stronger divisor test already settles the lane at 12.

The same shift calculation gives #085 a period of 8192 at nine bits. There, 37 and 165 collide at six low bits. A byte separates them. A surviving byte still owes a full power-of-two test. Try #084 on rows 7, 15 and 23. Two readings of six zeros are followed by eleven.

### Pascal’s triangle · labels and short lists

[The return ticket](cards/069/CRAB-APPLES.html) · [Row 118](cards/070/CRAB-APPLES.html) · [Row 820](cards/071/CRAB-APPLES.html) · [First column](cards/072/CRAB-APPLES.html)

At row 118 the price stays six while seven optimal lists shrink to one. At 820 every six-prime solution for three columns has a prime missing from the unique nine-prime solution for four columns. Try keeping 271. It will cost an extra place.

How can the small witness panels suffice? A list that works on all panels has to work on these. We enumerate all minima for the witnesses, then check that each one actually works on all panels. A missed panel has a common prime p at most the row number. Fix p and keep the columns that contain it. Python intersects subsets of the proposed list. Rust counts ordered tuples free of any other common prime from that list by inclusion and exclusion. A nonempty short panel can be padded by repeating a column, preserving its gcd. The empty panel is served by every nonempty list. This closes both directions at the stated budgets.

### What happens after the meter agrees?

[Shift](cards/087/CRAB-APPLES.html) · [Seven meters](cards/088/CRAB-APPLES.html) · [Two paths](cards/089/CRAB-APPLES.html) · [Last meaning](cards/091/CRAB-APPLES.html) · [Forecast](cards/093/CRAB-APPLES.html) · [One more reference](cards/099/CRAB-APPLES.html)

At #088 try eighteen changes. A single row meets seven meters together at each tested depth. The rows also preserve the earlier endings. Uncover base 67. The target asks for digit 24. All 67 possible row endings miss it. Since k < 67, every denominator through k! cancels modulo 67, so those endings exhaust the possibilities for this meter. At #091 only a row ending in 9 remains after three readings. The fourth removes every row. Calling that stronger certainty would be a mistake.

For #099, a scaled reading with modulus m repeats with stride m/gcd(m,420). Rust intersects the progressions. Python checks every permitted integer and every positive gap below the interval width. Ten panels isolate the true count but cannot identify every possible count.

### Memory · returning to the same reading

[Public reading](cards/092/CRAB-APPLES.html) · [Six endings](cards/094/CRAB-APPLES.html) · [One more bit](cards/095/CRAB-APPLES.html) · [378](cards/096/CRAB-APPLES.html) · [968](cards/124/CRAB-APPLES.html) · [Three labels](cards/125/CRAB-APPLES.html)

At #094 the six maximal low-bit classes have sizes 128, 32, 2, 2, 2 and 1. Two binary suffix classes are disjoint or one contains the other. An exact suffix in a zero-only cover must lie inside a single maximal class. That forces at least six, even though naming the individual futures needs 167 labels.

At #096 start at 378 and choose whether to hold the number fixed. The critical digit stream follows the odd root of 6t²+3t+1 = 0 modulo each binary precision, with position z = 1+4t. Python lifts every surviving address on each path. Rust probes four values of the cubic on an arithmetic progression. A residue shared by those four values persists on the progression by finite differences. It can discard a branch, count all its positions, or split it. At 40 bits the private costs differ by ten bits. Try replacing an entire digit stream by its 15-bit prefix.

At #125 the same depth labels must work with three different limits. At eleven changes, distinguish depths 9 and 10. At fourteen, distinguish 10 and 11. At forty-six, distinguish 9 and 11. Two labels cannot color that triangle.

### How many questions?

[Seven draws](cards/090/CRAB-APPLES.html) · [Fourteen swaps](cards/097/CRAB-APPLES.html) · [Clock trio](cards/098/CRAB-APPLES.html) · [137 witnesses](cards/121/CRAB-APPLES.html) · [The plan](cards/135/CRAB-APPLES.html) · [Exponents](cards/143/CRAB-APPLES.html) · [Divisibility](cards/145/CRAB-APPLES.html)

Ask two threshold questions at once and they have just three possible ordered outcomes. With seven draws that lost round leaves 96 places, short of 101. In #097 even a full parity transcript repeats after 16 starts. Two tied live starts leave three possible futures once a late copy joins. This is why a final private bit needs a panel naming every live start separately, conditional on 29 being the only bell.

For #098, any modulus above 142 is silent on 38, 47 and 142. Replacing it with modulus 1 leaves those three tests unchanged. The complete search up to 142 has a unique successful trio, with no 1. Hence no larger modulus can rescue an alternative on those three tests. For #121 the sum of low-digit agreements equals the layer-by-layer tally of unresolved neighbors. Only 98 and 2,146 demand all thirteen bits.

Try #145 before #143. Feed it 17 and watch it return 1. First checking the eighteen-label restriction fixes that false pass. For #143 the prime tests are necessary because each prime exceeds 16, so the count reduces on the row residue. Each new period is a multiple of its predecessor. Only survivors need lifting. Rows 0…16 and 33 realize the eighteen final labels.

### The square fit · a challenge for the next reader

[Move one bit](cards/100/CRAB-APPLES.html) · [Thirty-three](cards/103/CRAB-APPLES.html) · [Clearing the fractions](cards/104/CRAB-APPLES.html) · [Forty zeros](cards/105/CRAB-APPLES.html) · [The label test](index.html)

At 46 swaps, compare the 44 distinct nine-digit labels seen with fifteen zeros against the 44 seven-digit labels seen with ten. The deep labels 237 and 493 both become 109 modulo 128. Label 118 enters without a parent. How far do we need to tighten the test to expose it? **One more zero** takes the total down to 43. Choose nine digits at eleven zeros and all 44 separate again. The computation uses ordinary periods. The bridge from those periods to permanent roots belongs to the original proof.

For #103 both readers use a common 96-digit excerpt in the large example. The [additional root check](clip.py) computed the full integer prefix from the scaled factorial and compared those 96 bits, including the zeros on both sides of the run. It saved only a digest and the window. For #100 the six reported rows are supplied, so rerunning their tests cannot by itself certify that an earlier candidate is impossible.

## Unresolved

Which distinctions would disappear if we recorded only a final count?
