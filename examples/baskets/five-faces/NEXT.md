# Who supplied the eighth answer?

[Inspector](index.html) · [Current theorem](ARGUMENT.md)

An auditor receives the seven answers and a parity computed on lines 3, 5 and 6. One of the seven answers may have been mistyped. A trusted clerk could have calculated the parity before transmission. The recipient could also have calculated the very same formula after receiving the seven answers.

For a clean order the results agree. If the sender makes one typo on a protected line, the two workflows can give different answers. If the typo is on any other line, the extra field alone does not notice it. The full set of allowed rows matters.

## A hand argument for a stronger result

Suppose a designer may add an arbitrary bit for each row, without promising that opposites receive opposite bits. Demand distance four on all non-opposite distinct pairs. Pick any opposite pair A, A′ and any other row B. Their old distances to B sum to seven because the rows are complementary. The two new distances sum to eight. Of the two new bits at A and A′, exactly one must disagree with B. Thus A and A′ must receive opposite bits. The complementary restriction may be redundant. This argument is outside the present formal statements.

## Unresolved

How much protection survives if a recipient derives the extra bit after an error? Can a record separately state what was observed before transmission, what was recomputed afterward and what was inferred from the set of admissible rows? A related question concerns inventory slips that have no fixed positions at all.
