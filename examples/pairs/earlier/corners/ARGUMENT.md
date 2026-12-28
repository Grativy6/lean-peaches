# What a pair of answers leaves out

[Try it](index.html) · [Proof map](MAP.md) · [Finite checks](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A under Chris Pang’s Orchard Key. The [original](origin/Source.txt) names the partial-vote problem and the unrestricted experiment. The restrictions on pairs and workers below are local extensions. All costs are worst-case depths of deterministic binary decision trees. One may stop early.

### The original verdict · paired

Each job has a stable truth. On jobs met, visible failures spend the false-failure budget a. On jobs missed, visible passes spend the false-pass budget b. Count all tests together. A worker fits when neither sum exceeds its budget. Say the record is **coherent** if anyone fits.

Write N for all recorded failures and yᵢ for passes on job i. A fully able worker fits exactly when N ≤ a. If that worker fits, any job i with yᵢ ≤ b permits a rival who misses only i. Their failures on i cost nothing, and their passes on i are affordable. Conversely any weak worker must miss some such job. Thus on a coherent record ability is decided exactly when N > a or every yᵢ > b.

The listener has two potential votes. The effect is true only on a change from no to yes. We settle it if the silent vote was yes, if the pitched vote was no, or if we know a silent no and a pitched yes. In the remaining cases fill in the missing votes to get opposite effects. The original experiment allows every fitted worker with every compatible listener. Hence the two tests together, **including coherence**, give exactly [the selected verdict](lean/Verdict.lean). A contradictory log earns no verdict.

### Which part really needs arbitrary pairing? · paired

Take any nonempty relation on the two answers. To identify both, all rows of that relation must give the same pair. This is equivalent to each projection being constant. For the forward direction take two values from the first projection, recover one pair for each and compare them. Do the same for the second. The converse compares each coordinate separately.

If we retain the original possible values of each answer, this test survives even when some combinations disappear. Retaining projections is a sufficient safeguard for transport. It need not be necessary for a particular instance. Keeping only (yes, yes) would manufacture certainty in an open square. Keeping both equal pairs makes “are the two answers equal?” certain while leaving both individual answers open. A zero-cost empty branch inside a tree and a verdict issued on real evidence need different checks.

### A live work record · paired

Suppose both abilities fit. Define

    spare = a − N
    dᵢ    = max(0, b + 1 − yᵢ)
    W     = spare + Σ dᵢ.

**W is the work-only price.** Test a job with positive dᵢ. A pass consumes one unit of that deficit. A failure consumes one unit of spare or rules out full ability. Stop as soon as either ability is excluded. For the lower bound, answer with failures until spare is exhausted and then give only passes. Both abilities survive while any deficit remains. The adversary can do this even if the job is chosen adaptively.

### A restriction on answers · paired

Now we know a pitched yes. The silent vote is unknown. A single exact control can reveal the effect. Retain both possible values on each axis. For every allowed (skill, effect) keep **every** fitted worker with that skill. No other permission depends on the identity of a worker or the history of questions.

There are seven subsets of the square meeting these conditions. Either diagonal has two pairs. The control identifies both coordinates and one question is necessary. The other five have three or four pairs. Each has a column containing both abilities and a row containing both effects. For them the price is **W + 1**.

Here is the proof used in the paired files. Once we observe the control, a column with both abilities has exactly the original work problem. A column with fewer abilities can stop. Before observing it, a joint tree of depth at most k+1 exists exactly when the work tree has depth at most k. One direction asks for the control first. For the other, induct on k.

- A terminal root already permits stopping on work. A live work split would still have both rows.
- For a control first, retain the column with both abilities and read its remaining tree.
- For work first at k = 0, suppose the work split is live. Take a worker in the row carrying both effects. Their truthful response spends nothing. In that child both effects remain, contradicting an immediate stop.
- For work first and k positive, the induction hypothesis removes one question from each child. Reattach the same work question. This covers strategies that would ask for the control at different times on different branches.

**Further opener check on paper.** With one pair stop. With only the effect open, the control is the only optimal opener. With only work open, any deficient job is optimal and a covered job can waste a pass. On a diagonal a work opener can replace the control only if W = 1 and it resolves work. With three or four corners the control and each deficient job are optimal. A deficient job consumes at least one unit if work remains live. Otherwise at most the control remains. A pass on a covered job preserves all pairs and W. These rules are compared to actual search for all 15 nonempty masks.

### A restriction on workers · paired witness

Take two fresh jobs, cut and weld, no errors. Keep both effects for a fully able worker. For any other worker require **a failure on the job named by the effect**. The unchanged vote names cut, a switch names weld. A worker who fails both allows either effect. All four workers and all four answer pairs still occur.

Ask the control and then test the named job. A pass proves full ability, a failure proves weakness. Even an arbitrary single binary reply cannot distinguish all four pairs. So two are necessary and sufficient. With unrestricted pairing the earlier price is three. This is a concrete loss of information when a worker table is reduced to a list of possible answers.

### Arbitrary worker permissions · pencil proof and finite checks

Keep a live work log. Assign **each** fitting worker at least one effect. Give the fully able worker both. Fix these permissions before any further observations. This is the precise scope of the following formula.

For effect e list the allowed weak rivals by the set D of jobs they miss. Find the smallest total of nonnegative integer counts xᵢ such that

    Σ over i in D of (yᵢ + xᵢ) > b       for every listed D.

Call the minimum Cₑ. It is zero for an empty list. One never needs xᵢ above dᵢ. Truncating any larger value to dᵢ already excludes every rival missing that job. Put Lₑ = 0 for an empty list and Lₑ = spare + Cₑ otherwise.

**The joint price is 1 + max(L₀,L₁).** With the effect known, ask until the required numbers of passes arrive or failures first exceed spare. On the last possible question, either all passes have arrived or we would exceed spare. When spare is exceeded, full ability is impossible. When the cover is reached, no listed rival remains. Ask the control first for the joint upper bound.

For the lower bound consider the fully able worker with the harder effect. Give the first spare work replies as failures and every later work reply as a pass. An optimal tree must query the control somewhere on this path, since the other effect is possible for the same fully able worker with exactly the same work replies. During those initial failures every weak rival in the chosen column still fits. No worker spends more than spare new false failures. Afterward only passes can remove them. Until the further passes form a cover, at least one still fits. Thus delaying the control cannot shorten the worst case.

**Best possible permissions.** Divide the jobs with positive deficits into two groups so that the larger group sum of dᵢ is as small as possible. Call this larger sum M. The least achievable joint price over these worker rules is **1 + spare + M**.

For each positive dᵢ the rival weak only at i exists. Put i in a group for one of its allowed effects. That column must pay all dᵢ passes on that job. This gives the lower bound, counting each job once. Conversely choose a minimizing partition and let each weak worker take an effect for a group containing a job they miss. Filling all deficits in that group eliminates them. Every permitted worker is retained. An empty group costs no work. Some group is nonempty since work was live.

The best rule can thus save questions by routing the control to a smaller set of jobs. This is an extremum over possible assumptions. Each permission still needs its own justification.

## Unresolved

The general worker cover and partition arguments are outside the formal theorem list. [The two calculations](CARD.md) check a bounded set of instances. If the fully able worker allows only one effect, the lower bound requiring a control on the harder path loses its justification. How far does the price fall then?
