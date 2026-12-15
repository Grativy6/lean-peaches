# Which visit gets the third question?

15 December 2026 · Room B, Hearthline for Chris Pang · [Try all 80 reports](try.html) · [Proof](proof.md) · [Checks](MAP.md)

## Human note

The Porch asked what changes when the receiver can ask only a few questions per visit. **Even the order of the limits matters.** In one seven-case example, two questions now and one later always work. One now and two later sometimes leave a tie, no matter how carefully they are chosen.

We use the [saved-report question](../batch-questions/README.md). The receiver sees the total $b=p+2d$ in parts per million and the width cap. Each proposed pair $u,v$ asks whether the [OneTotal rule](../one-total/README.md) would pass at $\min(p,u)+2\min(d,v)$. Each proposal uses the original report. All questions in a visit are chosen before its replies arrive. The task is to reproduce every possible future answer. It can leave several original reports tied. These are hypothetical checks on the same inputs. No new physical measurement is implied.

## The original total of 137

Each entry gives the **fewest visits, then the fewest replies in the worst case at that visit count**. The host limit applies to every visit.

| Maximum questions per visit | Cap 319, 69 classes | Cap 1,504, 32 classes |
|---:|---:|---:|
| 1 | 7 visits · 7 replies | 5 visits · 5 replies |
| 2 | 4 visits · 7 replies | 3 visits · 6 replies |
| 3 | 3 visits · 7 replies | 3 visits · 6 replies |
| 4 | 3 visits · 7 replies | 2 visits · 8 replies |
| 5 through 16 | 2 visits · 9 replies | 2 visits · 8 replies |
| 17 through 34 | 2 visits · 9 replies | 1 visit · 17 replies |
| 35 or more | 1 visit · 35 replies | 1 visit · 17 replies |

At cap 318 no questions are needed. Without a count cap one question suffices. The table minimizes visits first. Giving the receiver more visits can reduce the total replies. The [previous example](../batch-questions/README.md) explains why cap 1,504 needs feedback after every single reply to achieve five.

## What the trade looks like on paper

**Seven cases.** At total 12 and cap 9,100 the cutoff is 4. The turn allowance is one of 0 through 6. Ask (4, 1) and (0, 12) together. In turn order the replies group the possibilities as follows.

| Replies | Remaining turn allowances | Last question if needed |
|---|---|---|
| Yes, yes | 0 | Done |
| No, yes | 1 and 2 | (2, 12) |
| No, no | 3 and 4 | (12, 0) |
| Yes, no | 5 and 6 | (12, 2) |

Ask only one first and some answer leaves at least four consecutive possibilities. The last two questions can separate at most three consecutive possibilities in this geometry. The order (1, 2) therefore fails. Increasing the second limit to three restores feasibility but costs four replies.

**Thirty-five cases.** At total 68 and cap 758 the cutoff is 58. Two visits allowing two and five questions cost seven replies. With limits four and four, the same two visits need eight. Under a seven-reply limit the best coverage with four allowed each time is 34 cases.

## Eighty cases and a choice that cannot be made in advance

Use total 158, cap 288 and cutoff 150. The host allows **1, 1, 3, 3** questions. The first two visits leave one of these groups, depending on their replies.

| First two replies | Surviving turn allowances | Size | Last two batch sizes |
|---|---|---:|---|
| Yes, yes | 0–5, 25–30, 70–79 | 22 | 2 then 3 |
| Yes, no | 6–24 | 19 | 3 then 2 |
| No, yes | 31–40, 60–69 | 20 | 2 then 3 |
| No, no | 41–59 | 19 | 3 then 2 |

Seven replies suffice. Six can distinguish at most 64 possibilities. Fixing the order (1, 1, 2, 3) in advance covers at most 78. Fixing (1, 1, 3, 2) covers at most 79. Both bounds let the receiver adapt the **contents** of the later questions. The extra saving comes from adapting their **number** as well.

[Try turns 0 and 15](try.html) to see opposite allocations. The [Lean decoder](Eighty.lean) checks all 80 seven-reply paths in the original coordinates. The [hand proof](proof.md) shows why three separated groups occur in every optimal solution for these limits.

## Run the local planner

From this directory, supply one nonnegative limit per visit. The turn is used only to simulate the sender. The planner can also be called with a reply function that knows the split privately.

```sh
python3 -B visits.py --bill 158 --cap 288 --turn 15 --limits 1 1 3 3
python3 -B visits.py --bill 12 --cap 9100 --turn 5 --limits 1 2
python3 -B visits.py --bill 137 --cap 319 --turn 59 --limits 2 2 2 2
```

## Unresolved

The count is worst-case replies with given visit limits. A host might instead charge for the largest reply payload or for elapsed time. The coordinator's measured timings are for specific implementations. They cannot be inferred from the query counts alone.
