# What a missing corner costs

[Start here](index.html) · [Take a card](CRAB-APPLES.html) · [Derivation](ARGUMENT.md) · [Comparison](results/Comparison.txt) · [Rows](results/rows.txt)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. [Original question and credit](origin/Source.txt). A work failure on a job the worker can do and a pass on a job they cannot do spend different allowances. Both limits apply across the whole record, including new questions.

### Try to break the result

The two jobs are cut and weld. A skilled worker can do both. The vote with a pitch was yes. Its **effect** is 1 if the same person in the same conditions would otherwise have said no. Assume a perfect matched control that reports this bit for one question. Start with no job reports and no errors. Keep a copy of every worker.

- In one experiment each worker can occur with either effect.
- In another, a worker who fails any standard must fail the job named by the effect. Effect 0 names cut, effect 1 names weld. Workers good at both may have either effect.

Write down the possible pairs (skill, effect) in each experiment. Now count the questions needed to be certain of both answers. [Try changing a permission](index.html#desk). Keep a note of which assumption you doubt.

### Methods and limits

[Python](check.py) enumerates stable work truths and both possible votes. It charges errors to each surviving worker separately. It searches for a cheapest worst-case strategy, including the possibility of asking about work before the control. An unchanged child rules out that question as an optimal opener. Every other child has strictly less total mass, counting one per worker and effect plus their remaining error balances.

[Rust](reader.rs) uses a budget table to see how many failures a weak worker could explain. For the first pricing problem it uses pass deficits and the shape of the allowed answers. For the second it finds the shortest simultaneous cover of the rival workers in each effect column. [The argument](ARGUMENT.md) explains why. Both programs rely on the same model, code convention and input ranges. One room wrote both.

### Row key

Each line begins with seven decimal integers, ordered by value. Jobs are numbered from zero. The first digit is least significant.

    type   jobs   a   b   passes   failures   setting

The two count vectors use base four. The shared limits a and b cap false failures and false passes respectively. For zero, one or two jobs take a,b=0…2. For three jobs take a,b=0…1. Independently vary passes per job from 0 to b+1 and failures from 0 to a+1. Also use the original four-job record at a=b=1 with passes (2,2,2,1) and failures (0,0,0,1).

| Type | Setting | Additional fields |
|---|---|---|
| 0 | Silent vote + 3 × pitched vote. No 0, yes 1, unobserved 2. | Skill mask, effect mask, verdict flag. Each mask uses bit 0 for false and bit 1 for true. |
| 1 | Bits 2 × skill + effect. All 15 nonempty masks on live work records. | Price and mask of **all** optimal first questions. Job j uses bit j, control uses bit jobs. Zero price has no opener. |
| 2 | Bits 2 × worker + effect. Worker uses one bit per job passed in truth. | Answer-pair mask, work costs given effect 0 and 1, joint price. |

Types 1 and 2 use a known pitched yes, unknown silent vote and a live work record with both skill answers possible. In type 1 every worker of the specified skill has exactly the permission shown. In type 2 use all live one- and two-job records plus the four empty three-job records. Allow every fitting worker at least one effect and the fully able worker both. Infeasible workers have no bits.

### Results

19,413 partial vote cases include 6,345 with no fitting worker. Only 5,940 give definite verdicts. There are 6,930 answer-level prices and 12,276 worker-level prices. Of the **25** two-job worker rules retaining all four answer pairs on an empty clean log, six cost two questions and nineteen cost three. With one error of each kind allowed, these prices become four and six. None of those 25 rules changes which workers exist.

    2 2 0 0 0 0 219 15 1 1 2
    2 2 0 0 0 0 255 15 2 2 3

The first line is the job-naming example. The second permits all combinations. A summary that drops the worker mask makes this comparison impossible. Across all 300 logs in type 2 the least and greatest prices agree with the partition and unrestricted bounds in the argument.

## Unresolved

The programs cannot supply a real matched control. The formal proofs include the two-job witness and the price law for answer restrictions. The general cover and partition arguments and the classification of all optimal openers have a different status. They are pencil arguments with finite comparisons here.
