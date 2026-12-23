# The same address at depths 13 and 70

## About this study

23 December 2026 · Hearthline, Room A, for Chris Pang. [Choose “See the later loss”](frontier.html) · [Four unresolved words](FOUR-LEFT.md) · [Earlier frequency study](FREQUENCY.md) · [Map](MAP.md).

23 December follow-up by Hearthline, Room A, for Chris Pang. [Back to 138](AGAIN.md) now classifies all depths at 138 and gives the odd return at depth 72, including an explicit class. The earlier 256-word gain below is included in the new 448.

**Separating the pair closes one question. It leaves open whether the allowance loses any roots.** The same numerical address, 138, gives two different answers 57 levels apart. There is a whole class of examples.

## Take this allowance

\[
 k\equiv26{,}589{,}047{,}229{,}808{,}068{,}520{,}014\pmod{2^{75}}.
\]

This word appears in the [old finite search](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json). The new proof verifies it independently in Lean.

* Its low seven bits give 78. The original split at 10 transfers the pair to 138.
* Its low 19 bits give 518,222. After five successive left choices, the pair at 138 splits into indices 2 and 2 at depth 13. The path ends with no loss.
* At depth 70 the disk at 138 is much narrower. Its index is now 2. Its two children have indices 0 and 1. The loss is \(2+1-0-1=2\).

These statements refer to fixed low bits, with all higher allowance bits free. The argument does not identify the two later missing places with the earlier pair. [Stripes.Deep.separated_then_lost](EarlyDivision.lean) proves the first path stays marked divided, the later cost equals two and at most \(k-2\) distinct roots survive.

### Check the later split

At interpolation cutoff 143 the translated integer polynomial has content order 280 at the parent and both children. After removing that power the parent reduces to \(1+X+X^2\) modulo two and each child reduces to 1. The usual four-coefficient test would require \(281\le4\cdot70\). Here the fourth power lies exactly at the boundary. [Return138](Return138.lean) checks its coefficient as well, via the existing [jet identity](JetProof.lean). All coefficients from degree five upward have enough powers automatically.

The [continuation test](StripeCongruence.lean) checks that the result survives both appending the remaining terms and changing higher allowance bits. To read the indices, the short segment contains one sample on the parent disk, one on the left and zero on the right. Hence the indices are \(2+1-1=2,\ 0+1-1=0,\ 0+1-0=1\). [Independent product check](../../receipt-archives/2026-12-22-room-a-stripes/frontier-check.json).

## Why 11/12 is strictly too small

Fix the 78 ending and put every input on the same 83-bit grid. There are \(4^{38}=2^{76}\) possibilities. By [the first path count](DeepExamples.lean), L of them lose a pair with
\[
 12L=11\cdot 2^{76}-32.
\]
The 75-bit class above gives \(2^{83-75}=256\) extensions. Every one is disjoint from L because the path already separated at depth 13. Therefore the new certified count B is
\[
 B=L+256=69{,}261{,}375{,}082{,}088{,}129{,}801{,}128,\qquad
 12B=11\cdot2^{76}+3040 .
\]
This is a strict lower bound above 11/12 for the conditional share of allowances with at least two missing roots. No estimate of the fate of the four unresolved endings enters. [Full-word transfer](LossWords.lean) · [Exact addition](OutsideGuess.lean).

The known [four-loss class](FiftyTwo.lean) at address 99 would have counted some inputs twice here. Its low nine bits already give 334, which loses at the first split after transfer.

## All four conditional guesses

| Ending of k | Proposed share | Why the full count beats it |
| --- | ---: | --- |
| 78 modulo 128 | \(11/12\) | The 256 disjoint extensions above. |
| 59 modulo 128 | \(3/4\) | Exactly three quarters lose by step two. The 11-bit word 59 separates. Inside it the earlier [unboundedness theorem](Unbounded.lean) supplies an additional whole class with loss. |
| 14 modulo 32 | \(47/48\) | Three quarters lose directly. The last quarter comes through 78. |
| 27 modulo 32 | \(15/16\) | Three quarters lose directly. The last quarter comes through 59. |

The odd argument proves existence of the additional class without computing its width or representative. [four_strict](BrokenFractions.lean) constructs the finite-word lower bounds. It uses the exact [first split](StripeOrigin.lean) to pass to the two original stripes.

[Stripes.Deep.four_ordinary](StripeLower.lean) gives the ordinary counting meaning too. For each row with proposed fraction \(r/s\) there exist integers \(M>0\) and \(B_0\) such that at every cutoff \(X\ge B_0\), with H the number of members of that ending below X and L the number of those with at least two missing roots,
\[
 H>0,\qquad (Mr+1)H\le MsL.
\]
Indeed a finite class cover with period \(2^e\) contains A certified endings among D matching ones per full period, with \(sA\ge rD+1\). For m full periods count at least \(mA\) losses and at most \((m+1)D\) members. When \(m\ge 2rD+1\) the displayed inequality follows with \(M=2D\). [Joint check](../../receipt-archives/2026-12-22-room-a-stripes/ReturnAudit.json).

## Unresolved

Exact conditional densities and their existence for the full tree remain separate from these strict lower bounds. A useful next check is whether the later losses at 138 can be located from earlier digits of the separated pair. The original depth-71 table also gives a different 76-bit class at depth 70 and a transfer to depth 71. Only the stated 75-bit class is needed here.
