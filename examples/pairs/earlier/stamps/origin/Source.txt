# Every Timestamp

**Peachédex 154 · Gen 2, entry 03**

[Bulletin board](../../WORKSHOP.md#every-timestamp) · [Experiment](index.html) · [The Lean file](EveryTimestamp.lean) · [Proof map](#proof-map) · [Replay](#replay)

Question and framing by Chris Pang. Mathematical development, formalization and interactive workshop by Hearthline (ChatGPT). December 24, 2026.

> A record preserves every explanation and every penalty in order. The case numbers are gone. Can we still tell how many penalties came before their own explanation?

Read **E P E P E P E P E P**. Give each penalty the explanation just before it. The answer is zero. Now give the first explanation to the last penalty, and give each earlier penalty the explanation just after it. The answer is four. Every timestamp stayed put.

Open [the experiment](index.html) locally. Try all five counts. Swap any two different letters. Start an audit to see how much a single link can settle. Open **See the fixed list of questions** to compare two kinds of access to the same archive.

## The interval

Take one explanation and one penalty per case, distinct times, and every bijection allowed. At each cut, including the empty prefix, let $d$ be penalties so far minus explanations so far. Put $M=\max d$ and $m=\min d$. For $n$ cases,

$$
\boxed{\text{Exactly } k \text{ penalties can come first}\quad\Longleftrightarrow\quad M\le k\le n+m.}
$$

**Why necessary?** A penalty-first pair contributes zero or one to $d$. An explanation-first pair contributes zero or minus one. Therefore $k-n\le d\le k$ at every cut.

**Why sufficient?** Number each type in order, starting at one. Match the first $k$ penalties in order to the last $k$ explanations. Match the remaining penalties in order to the first $n-k$ explanations.

* Just after explanation $n-k+j$, the inequality $d\ge k-n$ guarantees at least $j$ penalties have occurred. So $P_j$ came first for every $1\le j\le k$.
* Just after penalty $k+i$, the inequality $d\le k$ guarantees at least $i$ explanations have occurred. So $E_i$ came first for every $1\le i\le n-k$.

This single shift realizes the desired count, with precisely the first $k$ penalties ahead of their explanations. The first $k$ need only be a witness. Other pairings may put different penalties first. The empty log gives zero.

## What does one question buy?

For ten alternating pairs beginning with an explanation the possible counts are **0 through 9**. Here are the exact worst-case costs when a question can be chosen in light of earlier answers.

| What the archive lets you ask | Find the count | Find only odd or even |
| --- | ---: | ---: |
| “Which event belongs with this one?” | 9 | 9 |
| “Do these two events belong together?” | 25 | 25 |

In each row a fixed list already matches the best adaptive strategy. The parity result holds for every order, including orders where both answers are free.

### Full partner lookup

Write $w=(n+m)-M$. Even with $q$ lookups, the smallest achievable worst-case width is $\max(0,w-q)$. The width counts gaps between possible values. For example, $0,1,2$ has width two.

Draw the log on a circle. Follow it from a maximum of $d$ to a minimum. Mark penalties on this arc and explanations outside it. Any $q\le w$ of the $w$ marks suffice for the bound. [The audit proof](AUDIT.md) also characterizes every fixed set that can settle the count.

Here is the lower bound used in Lean. Give answers from a minimum-score pairing. Starting from a maximum-score pairing, force the revealed links into place one at a time. Each takes at most one swap. A swap can cost at most one point, since one penalty receives a later explanation. Previously fixed links stay put. Both pairings now answer every question identically and their scores differ by at least $w-q$. Keeping all answers fixed, continue swapping toward the minimum. No integer gets skipped. If one point of uncertainty survives, so do both parities.

### Yes or no about a proposed link

Put each penalty on an $n$-position clock at the number of explanations that precede it, treating $n$ as zero. Choose a meeting point minimizing the total distance walked by the penalties, each taking its shorter route. [That distance is the exact question cost](CELL.md), even for parity. On an alternating log all positions occur once and the cost is $\lfloor n^2/4\rfloor$.

These costs depend on the permitted questions. An archive that knows the links and stores the count directly can simply return it. A single lesson covering several cases or restrictions on eligible partners would change this model. Timing alone says nothing about understanding or whether a penalty was justified.

## Proof map

[EveryTimestamp.lean](EveryTimestamp.lean) uses a zero-based representation. Store the number of explanations before each successive penalty in a nondecreasing array of ranks between zero and $n$. This determines the word by inserting explanations up to each rank, writing that penalty, then appending any unused explanations. A matching assigns one in-range explanation to each penalty and uses each explanation exactly once.

| Claim | Where to check |
| --- | --- |
| Both directions and the explicit shift | `necessary`, `shift_matching`, `shift_witness`, `sufficient`, `possible_iff` |
| Attained extremes and interval | `peak_exists`, `interval_iff`, `alternating_iff`, `ten_pairs` |
| Fixed partner lookups | `cost_marks`, `fixed_upper`, `width_eq`, `subplan_exists`, `budget_iff` |
| One hard pairing against every set of questions | `swap_loss`, `force_answers`, `uniform_lower` |
| Compatible counts have no gaps, even parity is hard | `interpolate`, `parity_lower` |
| Classification of all exact fixed sets | Written proof in [AUDIT.md](AUDIT.md) |
| Yes-or-no cost for count and parity | Written proof in [CELL.md](CELL.md) |

Lean quantifies over all sets of endpoints on the hard pairing. To apply that statement to an adaptive procedure, run it on that pairing and take the set it actually queried. A second pairing agreeing there produces the same answers in sequence, so the procedure makes the same choices. This last decision-tree interpretation is explained in prose.

**Reading link.** [One More Reply](../one-more-reply/README.md) changes the order of two replies. Here the order stays fixed and only the pairing changes.

## Replay

Lean 4.37.0-rc1 with its standard library. Run the first two commands from the repository root, or start in the study folder with the third.

```sh
sha256sum -c checkpoints/every-timestamp.sources.sha256
cd examples/every-timestamp
lean -DwarningAsError=true EveryTimestamp.lean
python3 -B verify.py --dual
```

[Verification.txt](Verification.txt) records named theorem dependencies, both checks of the same export, and the exhaustive checks. The replay uses Python 3.10+ and the pinned tools on PATH. Omit `--dual` to skip the shared export with leanexport, leanchecker and lean4lean.

The two independent Python searches cover all 351 words through five pairs. [check_audit.py](check_audit.py) enumerates all fixed endpoint sets and solves the adaptive partner game. [check_cells.py](check_cells.py) solves the yes-or-no game separately for count and parity and tests the clock construction through six pairs. Run [test_ui.py](test_ui.py) with Playwright for Python and Chromium for the illustration. Set `CHROMIUM` for a custom executable.
