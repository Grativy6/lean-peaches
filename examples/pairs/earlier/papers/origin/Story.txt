# The pie fair

*Can I tell how many pies you sold if nobody ever prints your number?*

Mara runs the school pie fair. Some of the younger bakers are nervous about coming last. She takes down the leaderboard. Instead, she hangs a little chalkboard **between** each pair of neighboring stalls. On it she writes how many pies the two bakers sold together.

The stalls form a ring. Jo, at the gate, can see the labeled boards in order. She knows sales are whole numbers starting at zero. She knows no starting stock, no individual sales, no upper limit. The fair has closed. Everybody has stopped selling.

“Look,” says Mara. “If all six signs say two, you can't tell a thing.”

Jo draws three rows.

| A | B | C | D | E | F |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 0 | 2 | 0 | 2 |
| 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 0 | 2 | 0 | 2 | 0 |

“Those are all the possibilities,” Jo says. “Can I try writing the signs?”

## Six positive signs

Jo writes these totals clockwise.

| AB | BC | CD | DE | EF | FA |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 | 2 | 1 |

**Try to write two different ledgers.** There are still six stalls. Every board has a sale on it.

Call A's sales $t$. Then B sold $1-t$, C sold $1+t$, and D sold $-t$. Neither A nor D can sell a negative number of pies. That settles it. A and D sold zero. Everyone else sold one.

This is the smallest even ring of at least three stalls where all signs can be positive and still expose every sale. What makes six special?

## The alternating pencil

Compare any two ledgers with the same boards. If A gains $k$ pies, B must lose $k$ to keep AB fixed. C must gain $k$ to keep BC fixed. The change keeps alternating.

On an **odd** ring the change comes back to A with its sign reversed. So $k=-k$, forcing $k=0$. Even three boards reading 2, 2, 2 give the game away.

On an **even** ring, color the stalls alternately plum and gold, starting with plum at A. Let $p$ and $g$ be the smallest sales on plum and gold respectively in any one valid ledger. Add $k$ to every plum stall and subtract $k$ from every gold one. The exact condition is

$$-p \le k \le g.$$

Every integer there works. Every possible ledger arises this way. So there are **$p+g+1$ ledgers**, and each stall takes a different value in every one.

A genuine board reveals every sale exactly when the ring is odd or **each color has a zero**. On a four-stall ring every plum stall touches every gold stall, so those two zeros must share a sign. Six lets them sit opposite. Keeping every sign positive then requires at least four sales, one at each neighbor of the two zeros. Jo's example meets both minima.

## What Jo can actually compute

Those minima used a private ledger. Jo has only the signs. She numbers the stalls from 0, writes $r_i$ for sign $i$, and pencils a trial zero at A. She allows negative numbers in this scratch row.

$$c_0=0,\qquad c_{i+1}=r_i-c_i.$$

With an actual first sale $t$, stall $i$ must have $c_i+(-1)^i t$. Jo takes the largest $-c_i$ at even indices below $n$ as her lower limit, and the smallest $c_i$ at odd indices below $n$ as her upper limit. Closing the ring requires $c_n=0$ for even $n$, or $2t=c_n$ for odd $n$. She keeps only integers in the interval that pass that test. No survivors means the signs are inconsistent. Each survivor gives one complete ledger.

For six signs of two, the scratch row is $0,2,0,2,0,2,0$. The interval is $[0,2]$. For Jo's signs the row is $0,1,1,0,1,1,0$. The interval is $[0,0]$.

## Back at the gate

Mara restores the six boards of two. The school paper wants one more combined figure. The reporter offers **A plus C** or **A plus D**.

Try both on the three rows above. A plus C gives 0, 2, 4. A plus D gives 2, 2, 2.

“Send them A plus D,” says Jo. “I can already read it from the boards.”

$$A+D=(A+B)-(B+C)+(C+D).$$

On any even ring an opposite-color pair cancels the change. A same-color pair changes by $2k$ or $-2k$ and picks out the entire ledger. Moving the reporter's pencil **one stall** makes the difference.

If the aim is to leave at least two possible counts for every stall, run the interval check before putting the boards up. Then stick to opposite-color extras. Anyone who already knows one actual stall's sales can work out the rest.

## Replay

Open [PieFair.html](PieFair.html) offline. Try A plus C, switch to A plus D, then choose Jo’s challenge. The page tries every possible first sale directly.

The proof uses only Lean's standard library. Tested with Lean 4.37.0-rc1. Run in this directory with Lean on your path.

```sh
lean PieFair.lean
lean --run PieFair.lean 1 2 1 1 2 1
lean --run PieFair.lean 2 2 2 2 2 2
python3 replay.py --lean
```

In `PieFair.lean`, `forced` proves agreement with the walk through the closing entry. `exact_range` proves that the decoder gives precisely the feasible first sales. `unique_iff` connects its endpoints to unique recovery on genuine boards. `move_iff` and `fair_iff` prove the alternating change rule and the zero test. `stall_iff` and `pair_iff` settle individual stalls and the reporter's choice.

Run `python3 replay.py` for the independent check alone. It groups 75,504 ledgers on 3 through 8 stalls with at most 10 total sales by the signs they actually produce. Twice the total is printed across the boards, so no matching ledger can sit outside that sales limit. It checks every stall and every pair in each group. It also tries every board of 3 through 6 signs ranging from 0 through 3, including impossible ones. With `--lean`, the script compares the Lean decoder against all 70,290 valid boards and 4,734 impossible ones. All 75,024 agree.
