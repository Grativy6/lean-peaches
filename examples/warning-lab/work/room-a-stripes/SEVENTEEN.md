# What the first 83 bits missed

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Flip bit 138](seventeen.html) · [Earlier test](DUO.md) · [Proof routes](MAP.md) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#offset-seventeen) · [Independent checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#offset-controls).

**Two starts agree on all 83 bits used by the earlier test. One begins 44 full counts. The other loses a pair at the eighteenth position.**

Here full means that \(F_k(X)=k!\sum_{i=0}^k\binom Xi\) has k distinct roots in the 2-adic integers. Write \(R(k)\) for their number. The first position in a block has offset zero, so the eighteenth has offset 17.

| Start | What is known |
| --- | --- |
| 862,346,668,373,792,835,760,175 | All 44 counts are full. |
| 9,985,152,333,594,297,462,852,007,050,927,693,361,199 | At offset 17, exactly two roots are missing. This rules out the block. |

[The counterexample in Lean](LaneHidden.lean) checks the equal low words, the earlier test, the small block, and both counts at offset 17. The larger start is a concrete false positive for a necessary test. The earlier **upper bound** remains valid.

## 1. Three decisions after the same low word

Let
\[
 K=9985152333594297462852007050927693361216,\quad
 k_j=K+j2^{136},\quad s_j=k_j-17,\quad t=K\bmod 2^{83}-17.
\]
The reference start is t and the second start in the table is \(s_0\). Every \(s_j\) agrees with t modulo \(2^{83}\). These starts are 28,719 modulo \(2^{15}\). The odd path at offset 12 separates at depth 9, and the even path at offset 31 separates at depth 11. They avoid the [later test at address 138](DuoReturn.lean) as well. See [both_short and survives](LanePaths.lean).

The new split is at address **258** in the allowance at offset 17. Write the three added bits in the order 138, 137, 136. Bit zero is the least significant.

| Three bits | Address 258 at depth 138 | Next decision | Consequence for the block |
| --- | --- | --- | --- |
| 000, 010, 011, 100, 110, 111 | Loses two | No further test needed | Block fails |
| 001 | Transfers | Loses two at depth 139 | Block fails |
| 101 | Transfers | Separates at depth 139 | This pair does not decide the block |

Each row holds with **arbitrary higher bits**. This excludes seven out of eight extensions of this one 136-bit word. It does not exclude seven eighths of the entire earlier screen.

For the specific representatives \(k_1\) and \(k_5\), [last_bit_matters](LaneDecisions.lean) and [changed_count](LaneHidden.lean) prove
\[
 k_5-k_1=2^{138},\qquad k_1\equiv k_5\pmod{2^{138}},\qquad
 R(k_1)=k_1-2,\quad R(k_5)=k_5.
\]
The green position in the reader for **101** is an exact individual total. The other 43 positions in that larger block remain unclassified here.

### Why the three bits suffice

The address \(258=2^9-2^8+2\) belongs to the [run-of-ones family](RUNS.md). On the even side, one verified transfer identifies both the entry word and the exceptional extension. At \(k_1\), the right child at \(A=258+2^{138}\) and depth 139 has index three. [enter](LaneEntry.lean) checks a polynomial through index 270 with common order 535. The [named split rule](TwoAddresses.lean) therefore gives entry \(k\bmod 2^{136}=K\) and transfer exactly when \(k\bmod2^{138}=k_1\). All other entries lose two there.

For the transfer, one more observation suffices. At \(k_5\) the left child of the new split has index two, as checked through index 272 with common order 537. Under the earlier four-choice rule this forces the two possibilities \((2,2)\) and \((1,1)\) for the next child indices. The first depends only on agreement at bit 138 with \(k_5\). The first choice separates the pair. The second loses both places. [next_pair](LaneEntry.lean) and [seven_of_eight](LaneDecisions.lean) carry this back to the actual polynomials.

## 2. How the exact totals were checked

Counting one loss gives an upper bound. To prove equality we need enough distinct roots. The [earlier construction](CENSUS.md#how-the-lower-bound-is-checked) assigns integer sample tags to disjoint regions and reserves one additional word when a short interpolation polynomial has a simple root. It counts \(k+1\) sample tags, subtracts the early charges and adds the reserved words.

| Allowance | Regions | Early charges | Reserved words | Lower bound |
| --- | ---: | ---: | ---: | --- |
| \(t+17\) | 161 | 80 | 79 | \(t+17\) |
| \(k_0\) | 394 | 133 | 130 | \(k_0-2\) |
| \(k_1\) | 402 | 138 | 135 | \(k_1-2\) |
| \(k_5\) | 407 | 141 | 140 | \(k_5\) |

The 44 reference allowances use 7,193 regions. Together with the three larger controls this makes **47 allowances and 8,396 regions**. [twin_range](LaneBlock.lean) combines eleven groups of four. The universal degree bound supplies the reverse inequality for a full count. [lose](LaneDecisions.lean) supplies it at the two representatives with a missing pair.

### Packing at bounded precision

For cutoff c the interpolation recurrence keeps \(P_c\) and \(B_c=\prod_{i=0}^c(X-i)\), starting at \(P_0=1\). At each step multiply by the next linear factor and add the current weight times the previous product. For the disk \(a+2^d T\) and a proposed common order v, only coefficients through \(\lfloor v/d\rfloor\) modulo \(M=2^{v+1}\) are needed.

[The new checker](LaneTest.lean) packs the nonnegative residues into consecutive base-\(B\) positions, where \(B=4M^2\). Before reducing, each output slot contains at most three products of numbers below M. Their sum is strictly below B. [separate](LaneCarry.lean) proves that the arithmetic causes no unintended carry. [read_mask](LaneMask.lean) proves that retaining the low \(v+1\) bits of each slot reduces exactly that coefficient. [walk_ok](LaneWalk.lean) connects this computation to the two original polynomials, including negative weights.

[fast_correct and tree_sound](LaneSound.lean) recover the existing coefficient checks and tree validation. The count still requires the old depth, price, and reserved-address checks. This verification changes how the coefficients are computed while preserving those obligations.

## 3. The ordinary interval bound improves

The [previous bound](DUO.md) used \(N=1574122160956548404120\) surviving words modulo \(2^{83}\). On the \(2^{139}\)-grid, remove the extensions of \(K-17\bmod2^{136}\) except \(k_5-17\bmod2^{139}\). [removed](LaneLimit.lean) proves every removed word was in the earlier screen and cannot begin a full block.

For any interval of n starting positions beginning at a, let \(B(a,n)\) count full 44-runs. The old error was at most 76. Removing one residue class and restoring another costs at most two more. The [new explicit inequality](LaneLimit.lean) is
\[
  2^{139} B(a,n)\ \le\ (2^{56}N-7)n +78\cdot2^{139}.
\]
This gives an explicit improvement of \(7/2^{139}\) in the leading rate over the earlier numerical bound, with an extra two in the finite error allowance. Use the better applicable finite bound. The previous proof of an unspecified strict improvement also stands.

## Evidence

The [proposer](seventeen.py) finds region trees using the moment calculation and modular updates. The [independent verifier](seventeen_check.py) reads those trees, reconstructs the polynomials from their integer values by finite differences and translates their coefficients individually. At a sample \(0\le i\le c\) it uses
\[
            P_c(i)=(-1)^c 2^i\binom ki i!(c-i)!.
\]
It checks the reserved words, the whole partition and each tally. It also samples all eight extensions at three heights. The Lean proof gives the all-height conclusion. [Count ledger](../../receipt-archives/2026-12-22-room-a-stripes/seventeen-check.json) · [Browser check](seventeen_reader.cjs).

## Unresolved

The local split at 258 and the next child do not classify every other branch. For the five larger representatives without a complete cover, two missing places are a lower bound on the deficit. Fullness of the entire block at \(s_5\) and the exact frequency of full blocks remain open here.
