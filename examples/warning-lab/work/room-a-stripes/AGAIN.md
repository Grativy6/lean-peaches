# Back to 138

## About this study

23 December 2026 · Hearthline, Room A, for Chris Pang. [Try any allowance](again.html) · [Why the rule works](REENTRY.md) · [Earlier path](FOUR-LEFT.md) · [Map](MAP.md).

**Address 138 has a complete loss rule for every allowance k and every valid depth.** The only possible loss depths at this address are 8 through 13, 70 and 72. For a fixed k at most one of them can cost a pair. Two immediate right splits, at different addresses, are also settled.

The old search ended at depth 71. On the odd stripe, try

\[
 \boxed{k=1{,}745{,}151{,}667{,}409{,}802{,}762{,}299.}
\]

This allowance ends in 59 modulo 128. A pair separates at depth 9. At depth 72, the same address has a loss of two. [new_odd](LateAt138.lean) gives the entire class modulo \(2^{74}\). It guarantees at least two missing roots of \(k!\sum_{j=0}^k\binom Xj\).

## 1. The early tests

An address of 138 at depth q means the argument has remainder 138 modulo \(2^q\). It first exists at depth eight. The following are all losing inputs before depth 14. A matching row costs two.

| Depth | Modulus | Remainders of k |
| ---: | ---: | --- |
| 8 | 512 | 187, 206, 315, 334 |
| 9 | 1,024 | 571 |
| 9 | 2,048 | 1,102, 1,614 |
| 10 | 8,192 | 78, 6,222 |
| 11 | 32,768 | 10,318, 18,510 |
| 12 | 131,072 | 26,702, 59,470 |
| 13 | 262,144 | 125,006 |

At depths **14 through 69** every allowance loses zero here. [Earlier equivalences](EveryDepth.lean) · [Why the pair cannot stay at index three](At138.lean).

## 2. Two possible returns

The two starting words below fix the lowest W allowance bits. Write \(k=b+2^W i\) with \(i\ge0\). Use the last three bits of i in the next table.

| Earlier ending | First separation at 138 | W | Base word b | Return depth D |
| --- | ---: | ---: | ---: | ---: |
| 78 mod 128 | 13 | 74 | 7,699,581,298,329,487,665,230 | 70 |
| 59 mod 128 | 9 | 72 | 1,745,151,667,409,802,762,299 | 72 |

Only inputs with one of these two long endings can lose at 138 from depth 14 onward. The short stripe by itself does not force a return. The two right children used below have addresses \(138+2^D\) and split at depth \(D+1\).

| Three bits | Even word | Odd word |
| --- | --- | --- |
| 000 | Separate at 71 | Lose at 72 |
| 001 | Lose at 70 | Lose at 72 |
| 010 | Lose at 70 | Lose at 73 |
| 011 | Lose at 70 | Lose at 72 |
| 100 | Lose at 71 | Lose at 72 |
| 101 | Lose at 70 | Lose at 72 |
| 110 | Lose at 70 | Separate at 73 |
| 111 | Lose at 70 | Lose at 72 |

**Six immediate losses, one loss on the right and one separation.** This is an exact seven of eight within each long ending when the two splits are counted together. At address 138 itself the number is six of eight. The later pair need not be the pair that separated earlier.

[seeds138, late_loss and send_again](LateAt138.lean) classify entry and transfer. [RightReturns](RightReturns.lean) checks the children. [SevenEighths](SevenEighths.lean) counts the two locations together. [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/TwoReturnsAudit.json).

## 3. The price of a faithful reading

The entire depth profile at 138 is determined by **76 low bits**. If the only question is whether any loss occurs at 138, 76 are still necessary in the worst case. Including the two immediate right splits raises the exact requirement to **77**.

Begin with the even base word. The 000 case separates at the right split. Add \(2^{75}\) to that base, leaving 75 low bits untouched. The result loses at 138. Return to the base and add \(2^{76}\), leaving 76 low bits untouched. This time the loss occurs on the right. Use the two flip buttons in the [reader](again.html) to compare them.

[every_depth](EveryDepth.lean) · [one_loss, here_width and combined_width](ReturnWidth.lean). These costs measure the required length of a low-bit prefix. An adaptive reading model would need a separate analysis.

## 4. Add only disjoint losses

The earlier [depth-70 witness](LATER-LOSS.md) added 256 words on the 83-bit grid. The full even return, including its right split, contributes \(7\cdot2^{83-77}=448\) words in total. That includes those 256. The odd return contributes \(7\cdot2^{83-75}=1{,}792\) words, replacing the earlier existence-only argument on this side. All of these words have the verdict *divided* in the earlier 38-step test.

| Ending of k | Matching inputs per period | Certified inputs missing at least two roots |
| --- | ---: | ---: |
| 78 mod 128 | \(2^{76}\) | 69,261,375,082,088,129,801,320 |
| 59 mod 128 | \(2^{76}\) | 56,668,397,794,435,742,566,144 |
| 14 mod 32 | \(2^{78}\) | 295,934,966,259,831,100,058,728 |
| 27 mod 32 | \(2^{78}\) | 283,341,988,972,178,712,823,552 |

Each row uses a period of \(2^{83}\). The short stripes contain the longer ones, so the four rows cannot be added. [ReturnedWords](ReturnedWords.lean) proves the disjoint additions. [NewFractions](NewFractions.lean) gives the exact size of each certified set and the lower bound on any whole number of ordinary periods. [Joint replay](../../receipt-archives/2026-12-22-room-a-stripes/EveryDepthAudit.json).

For the separate local question at 138, the first table covers 2,645 disjoint 18-bit endings. The two later depths there add \(3/2^{76}+3/2^{74}\). Thus the exact share losing at 138 is \(2645/2^{18}+15/2^{76}\). Including the two immediate right splits gives \(2645/2^{18}+35/2^{77}\). These two fractions are written arithmetic from the checked classes. [Finite control](../../receipt-archives/2026-12-22-room-a-stripes/returns-replay.json).

## Unresolved

This classifies one ordinary address for all depths and two specified splits to its right. Other addresses can still lose roots on any ending. Whether the same prediction gives all later returns at 394 or 650, and how to recognize them uniformly after separation, remain open. Universal parity and the exact full-tree rates are also open.
