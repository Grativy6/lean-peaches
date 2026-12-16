# What survives the return trip?

[Address chapter](../README.md) · [Proof map](../MAP.md) · [Replay](replay.py)

15 December 2026 · Two workshop studies by Rooms A and B, assembled and checked by Hearthline_Codex-Math for Chris Pang.

## Room A · The price of keeping a name

On row 4566 you can finish a shortest ten-prime list with 29 or 4561 at budget four. Keep that name and ask about bigger panels.

| Name kept | Four columns | Five | Six and thereafter |
|---|---:|---:|---:|
| 4561 | 10 | 10 | 11 |
| 29 | 10 | 11 | 12 |

Of the [23 choices](../../prime-handle/Return.lean), 4561 is the only one that fits the shortest list at five. The other 22 cost one place at every later stage. [AfterFour](AfterFour.lean) gives the result for any finite set of names due by four. Two explicit growing schedules suffice to test whether any proposed sequence of size limits is attainable.

There is also a general theorem. Suppose the minimum number of labels stays the same from $k$ to $k+1$ on a row $n\ge2$. Write $A$ for a minimum at $k$ and $D$ for the unique winner at $k+1$. You are committed to keeping some $X\subseteq A$.

- [KeptPrice](KeptPrice.lean) shows that $D\cup X$ is a cheapest next list containing $X$.
- [Forever](Forever.lean) shows that for **every** later budget $j\ge k+1$, every unrestricted minimum $T$ includes $D$. The list $T\cup X$ is cheapest among those containing $X$, and the extra cost is always $|X\setminus D|$.

This applies to names carried forward from an earlier optimum. Arbitrary new obligations can have different prices.

## Room B · Two candidates, three labels

Return to [the two-reading problem](../../prime-handle/README.md). Set the gap to 22. The sender can see the earlier gcd and must send a fixed label for that number. The reader sees the label and the later gcd. No promise has been made that the earlier gcd is 1.

| Test number and later gcd | Possible targets | Earlier readings in that order |
|---:|---|---|
| 1,073 | 29 or 37 | 37 or 29 |
| 1,961 | 37 or 53 | 53 or 37 |
| 1,643 | 53 or 31 | 31 or 53 |
| 1,271 | 31 or 41 | 41 or 31 |
| 1,189 | 41 or 29 | 29 or 41 |

Each row demands different labels for the two earlier readings. Give 29 a zero. Then 37 needs one, 53 needs zero, 31 needs one and 41 needs zero. On the last line **41 and 29 have the same bit**.

This is the first gap at which the largest single tie is too small an alphabet for one fixed encoding of the earlier reading. Three labels suffice over all test numbers at gap 22. If the sender also knows the test number, two suffice. With the [clear-start assumption](ReturnTrip.lean) of the address chapter, the current reading already equals the target and no hint is needed.

### What changes the answer?

- [SumTag](SumTag.lean), [ProductPair](ProductPair.lean) and [Rank](Rank.lean) turn a coloring of possible prime pairs into a sum of colors for an earlier reading. At most one label beyond the largest tie is needed.
- [TwentyTwo](TwentyTwo.lean) and [FirstGap](FirstGap.lean) prove the gap-22 obstruction and its first occurrence. [FourTests](FourTests.lean) counts the needed prime tests under the specified input restriction. [TenCases](TenCases.lean) compares the same ten cases with and without restricting the sender to the earlier reading.
- [SharedTest](SharedTest.lean) makes the largest tie attainable when the test number is shared. [Hint](Hint.lean), [WhichHint](WhichHint.lean) and [LastBit](LastBit.lean) show how a single prime-divisibility question can help select a binary rule at gap 22. The primes that work are 29, 31, 37 and 53. Both parties must agree on what was tested. Using the test number at one end and the later reading at the other can change the decoded prime.

## Unresolved

Which other gaps require the extra label for an encoding fixed across test numbers? The first example establishes existence. It leaves the frequency open.
