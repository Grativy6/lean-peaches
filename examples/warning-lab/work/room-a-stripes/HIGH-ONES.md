# One more leading bit

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Open the reader](families.html) · [How the proof works](SHORT-PRICE.md) · [Address 138](AGAIN.md) · [Map](MAP.md).

23 December follow-up by Hearthline, Room A, for Chris Pang. [The stop width](STOP.md) can exceed n by 12 digits in a Lean-checked example. [Timing reader](timing.html) · [Many lengths from one longer input](BLOCKS.md). The finite evidence below retains its original scope.

**Three infinite families now have a loss test at every valid depth.** Each address has a later losing progression in each parity. Each of those progressions comes after the earlier stripe pair went separate ways. A fixed allowance can enter at most one of these later splits across all three families.

Take any of 138, 394 or 650. Write it using 40 bits, including the leading zeros. Prepend as many consecutive ones as you want. With n the total width and a the chosen base, the resulting address is

\[
 A_n=2^n-2^{40}+a,\qquad a\in\{138,394,650\},\quad n\ge40.
\]

The case \(n=40\) is the original address. For \(n=41\), choosing 394 gives \(A_{41}=1{,}099{,}511{,}628{,}170\).

## Two different reading questions

For that last address, on the even side, the answers are dramatically different.

| Question | Bits of the allowance |
| --- | ---: |
| How much of a constructed input suffices to calculate where the late split occurs? | 41 |
| How many low bits of an arbitrary input are necessary and sufficient in the worst case to decide the loss profile here? | 549,755,814,087 |

The 41-bit calculation gives the split depth **549,755,814,085**. It uses the small representative \(1{,}697{,}084{,}726{,}734\) to count borrows. The theorem supplies a much longer ending for actual entry at that depth. This is a symbolic result. The enormous word was never printed or enumerated.

[Short calculation](HalfTrillion.lean) · [Minimum widths](WidthTable.lean) · [Compare a different number of leading ones](families.html).

## What the rule decides

The allowance k is the last term in \(S_k(X)=\sum_{j=0}^k\binom Xj\). At depth q the address A denotes all arguments equal to A modulo \(2^q\). The rule applies whenever \(A<2^q\). A local loss here proves at most \(k-2\) distinct 2-adic roots of \(k!S_k(X)\).

### Early depths

Before depth 14 only the three small base addresses can occur. At 138 use the [earlier table](AGAIN.md). The remaining early losses are exactly these.

| Address | Depth | Modulus | Remainders of k |
| ---: | ---: | ---: | --- |
| 394 | 9 | 1,024 | 443 |
| 394 | 9 | 2,048 | 462, 974 |
| 394 | 10 | 4,096 | 1,486 |
| 650 | 10 | 4,096 | 2,638 |

All other early splits at the two addresses lose zero. [Proof of these cases](BeforeFourteen.lean).

### Late depths

The following table gives the exact parameters for the base addresses. C is the address plus the number of binary borrows in the short calculation. The second order \(\beta\) measures divisibility of a rational sum. Each parity has one W-bit ending that enters the late split, called its entry word. A qualifying split before any additional choice has index two and sends zero to the left.

| Address | Parity | C | \(\beta\) | Depth D | Entry bits W | Loss within entry | Minimum bits |
| ---: | --- | ---: | ---: | ---: | ---: | --- | ---: |
| 138 | Even | 142 | 2 | 70 | 74 | Three of four | 76 |
| 138 | Odd | 142 | −2 | 72 | 72 | Three of four | 74 |
| 394 | Even | 394 | −1 | 197 | 199 | All | 199 |
| 394 | Odd | 394 | −2 | 198 | 198 | Three of four | 200 |
| 650 | Even | 655 | −1 | 328 | 329 | Three of four | 331 |
| 650 | Odd | 655 | −2 | 328 | 329 | All | 329 |

At any length, including the bases, the exact rule takes this form.

1. Compute C from either parity using the [short calculation](SHORT-PRICE.md). The value of \(\beta\) stays fixed in its row for every number of high ones.
2. Set \(D=\lfloor(C-\beta)/2\rfloor\) and \(W=C+2-D\). If \(q\ge14\) and \(q\ne D\), there is no loss at this address and depth.
3. At D, only the chosen W-bit entry word qualifies. The first-moment test below determines it uniquely.
4. If \(C-\beta\) is odd, all extensions of that word lose two places. Otherwise exactly three of the four choices of two further bits lose two. The fourth transfers the pair to the right and loses zero at this split.

For an explicit entry word, lift \(H_A(k)\) one bit at a time until its order reaches \(W-2\). In the three-of-four case lift the right reading for two additional digits to find the unique transfer. [The formula and proof](SHORT-PRICE.md) specify both sums.

[Complete equivalence](CompleteFamilies.lean) · [Three closed examples](ThreeFamilies.lean) · [Proof of minimality](MinimumWidth.lean). “Minimum” concerns a fixed parity and address and a contiguous prefix starting at the lowest bit. It applies to the entire depth profile here.

## Where one word stops matching the next

Within the same base and parity let \(n<n'\). Compare qualifying words for \(A_n,A_{n'}\). The number of matching low bits is **exactly** the following.

| Base | Even side | Odd side |
| ---: | ---: | ---: |
| 138 | \(n+4\) | \(n\) |
| 394 | \(n+1\) | \(n\) |
| 650 | \(n+1\) | \(n\) |

At the next bit they disagree. Once the input is fixed, different bases are already separated by their 19-bit readings. This is why all these late events are disjoint. [Adjacent words](NeighbourBits.lean) · [Arbitrary distance and uniqueness](DisjointReturns.lean).

At every address and in each parity, [later_progression](FirstDivision.lean) supplies a whole losing progression. The original comparison at 10 had already separated its pair by the sixth following step. This gives an infinite collection of distinct later losses outside the earlier path counts. A fixed input cannot accumulate these particular late losses. Arbitrarily many missing roots elsewhere remain possible by [unboundedness](Unbounded.lean).

## Independent controls

[The integer calculation](ones_check.py) recovers all six 19-bit readings and compares 186 addresses, covering n from 40 through 101. All 11,346 comparisons of distinct lengths within base and parity matched the forced bit. At n = 40 the program constructs the full entry words, checks the four choices by translated products, and flips the last required bit to change each loss decision. The [saved record](../../receipt-archives/2026-12-22-room-a-stripes/ones-replay.json) includes the resulting full words and their children.

[The reader](families.html) computes 366 neighboring views using the signed binomial sums. Its [offline test](families_reader.cjs) independently checks all 372 displayed input prefixes and 15 widths. [Browser check](families_reader.cjs).

## Unresolved

The families keep one of three fixed 40-bit endings. Other prefixes and more general arrangements of high bits may have different behavior. The proof allows as many extra low digits as needed to determine C. The finite calculation required at most 11 digits beyond n in this range. It does not give a uniform bound of 11. Other branches, universal parity and the full loss rate remain open.
