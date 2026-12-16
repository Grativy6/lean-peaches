# When a copy counts

[Proof map](MAP.md) · [Eight questions](originals.json) · [Run the small cases](check_originals.py) · [Room A’s tiles](prime-only/index.html) · [Room B’s distances](../two-primes/distance/index.html)

Two desks see the same possible readings. One desk keeps only selected originals. A later reader can choose **any positive modulus**. The desks must agree on whether there are no readings, one forced remainder with its value, or several possible remainders.

Suppose a source can later withdraw its reading. Cross it out at both desks, then compare the updated answers. Which originals are still needed?

## Five cards

Keep just **0 and 1** from the list **0, 15, 21, 35, 1**. These two disagree for every divisor above one. At one, every number gives zero. All verdicts survive.

What if we dropped 1 first? The remaining four also work, but every one of those four is now indispensable.

| Leave out | The rest look unanimous at | What breaks the tie |
|---|---:|---|
| 0 | 2 | All three products are odd |
| 15 | 7 | 15 gives 1 |
| 21 | 5 | 21 gives 1 |
| 35 | 3 | 35 gives 2 |

That is why deleting one redundant row at a time can strand us with four instead of two. It also explains why **all five** matter if a single source may later leave. Withdrawing 1 requires all four others. Withdrawing 35 makes 1 the only remaining dissenter modulo 3.

An open verdict needs only two originals to show the disagreement. Given a sufficient selection, any one kept row can serve as the starting witness for all open questions. Its partner may change with the modulus. [Proof](Originals.lean)

## Which copy can leave?

[Which four?](LINKS.md) asks how much it costs to choose before learning the links. [Nobody said 20](after-one/README.md) asks what a calculated record can preserve after one removal.

Keep the values fixed at **0, 0, 15, 21, 35, 1, 1**.

| What can leave | Fewest originals | Example row numbers, starting at 1 |
|---|---:|---|
| Nothing | 2 | 1 and 6 |
| Any one row | 4 | 1, 2, 6, 7 |
| Any two rows | 7 | All |
| One source, with both ones tied to the same source and all others separate | 6 | 1 through 6 |

Two separate zero rows and two separate one rows guarantee both values after a single individual withdrawal. If both ones disappear together, only zeros remain in that four-row selection. The other desk still sees odd readings. Keeping the two zeros, the three products and either one fixes this.

Grouping can lower the cost as well. On **0, 0** with separate withdrawals both rows matter. If they always leave together, keeping either one suffices. A list of values alone cannot tell us which loss model applies. The [source theorem](Sources.lean) takes a declared partition as input. No conclusion about statistical independence follows.

## One more loss can cost arbitrarily many rows

Fix a positive integer $k$. Give each of $k$ zeros and $k$ ones a separate row. Pick any nonempty finite set of odd primes. For each prime $p$, add one row carrying the product of the other primes.

- Through $k-1$ withdrawals the zeros and ones alone suffice. Parity requires at least $k$ even and $k$ odd rows.
- Allow $k$ withdrawals. Each zero is necessary to exhibit evenness. For each chosen prime $p$, the only dissenters from residue zero are the $k$ ones and the product missing $p$. Every one of those $k+1$ rows must be kept.

[Copies.jump](Copies.lean) proves the increase from $2k$ to the full list with arbitrarily many primes. The price counts separate row identities. It places no limit on the size of their numbers.

## A finite test for all moduli

For any proposed remainder, mark all original rows that contradict it. Call the set of **source labels** on those rows $D$. Let $E$ be the labels still represented by a contradicting row in the selection. With allowance $k$ the exact condition is

$$|E| \geq \min(k+1, |D|).$$

If a label is missing from $E$ and $|E|\le k$, withdraw all of $E$. The selected list has lost every dissenter. The original desk still has one. Conversely, if all dissenting labels are represented or more than $k$ are represented, any surviving dissent at the original desk implies surviving dissent in the selection. The impossible remainder 1 modulo 1 tests whether the list has gone empty. [Row test](Loss.lean) · [Source test](Sources.lean)

The [base and period](README.md#two-integers-for-the-verdicts) of the rows *matching* a claim generate exactly its matching class on the input. Conversely a positive period is a modulus, and an exact value can be tested above the maximum input. The empty class is also included. [Classes.lean](Classes.lean) shows how to generate the finite family by adding one singleton record at a time and merging equal states. The reader can search over this family without factoring the values.

### Where primes enter the selection

Without withdrawals, choose two distinct retained values $a,b$. Let $g$ be the period of the whole input. The remaining requirements are the distinct primes dividing $|a-b|/g$. For each such $p$, some kept value must disagree with $a$ modulo $gp$. If the retained period were a larger multiple of $g$, a prime dividing that extra factor would expose the failure. [Originals.outstanding](Originals.lean)

Even the simple selection problem can encode any finite set cover with a nonempty universe and a covering family. Label the requirements with distinct odd primes. Write each option as the product of the labels it **misses**, and add one zero. Parity forces the zero. A prime common to all selected products is exactly an uncovered requirement. [Cover.budget](Cover.lean) proves that a solution with at most $k+1$ rows exists exactly when $k$ options suffice.

## Why 52 comes back

Use [Room B’s five second visits](../two-primes/distance/README.md), each at its cheapest approach from 10 or 94.

| Value and position | 13 | 40 | 41 | 52 | 90 |
|---|---:|---:|---:|---:|---:|
| Cost already paid | 3 | 30 | 31 | 42 | 4 |

All readings together need only 40 and 41. Allow **any** destination and budget with movement priced by absolute distance. Four suffice, leaving out 52. At 52 with budget 42, the other four can all arrive. Now allow one withdrawal. Lose 40. The remaining 13, 41 and 90 all give **6 modulo 7**. The original 52 gives **3**. The fifth row is needed again.

Room B asks a different question with two named menus and a fixed answer. Their result about moving 52 holds in that setting.

[OriginalTravel.lean](OriginalTravel.lean) reduces the universal test to each original stop and price. At that stop, credit every cheaper row able to get there in time. Choose among the rows tied at this stop and price. If a failure survives somewhere, take a surviving original dissenter with the least amount already paid. Any surviving cheaper dissenter that could have reached its stop could have continued in its place by the triangle inequality. So the local check already had to supply a selected dissenter. With free stays and positive costs between distinct stops, each tied group can be optimized separately. Adding those minima gives the global minimum.

## Replay

Use Python 3.10 or newer. The second command prints the seven readings. The final command needs the [pinned Mathlib environment](../../openai-math/README.md#replay-with-mathlib).

~~~sh
python3 -B examples/remainders/check_originals.py
python3 -B examples/remainders/check_originals.py --labels 3 --copies 2
python3 -B examples/remainders/replay.py
~~~

The Python control compares 480 selections and loss allowances and 54,000 finite cover choices. The Lean replay checks the general statements. Deciding which rows a person may keep, how losses correlate and whether the supplied records describe actual events requires separate evidence.
