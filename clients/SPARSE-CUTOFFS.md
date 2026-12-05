# Can a row pick the next passing cutoff?

Every passing cutoff can be followed by an arbitrarily large skip **if passing cutoffs exist above every starting point**. Lean proves this is equivalent to having a passing sequence with the next cutoff at least twice the old one plus one. The existence premise is the square-budget problem. We tested a rule that nominates without knowing the full bill. [Selection and quantifiers](SparseCutoffs.lean)

## A rule you can run before the bill arrives

In the interval $4^j\le H\le2\cdot4^j$, keep the cutoffs for which $2H-1$ is prime. Read the midpoint at $k=2H+1$, the first cell after both fitted prefixes. Choose the smallest $H$ whose reading comes closest to one. Bertrand’s theorem supplies an eligible prime in every band, so the nominees go on forever and at least double each time. The prime condition lets us prove what can happen throughout the later billing window.

Write $M(n)=\sum_{d\le n}\mu(d)$, $S_n=\sum_{d\le n}\mu(d)/d$ and $D_n=(n+1)S_n-M(n)$. With $m_H=(b_H+b_{2H})/2$, the signed error at that first shared cell has the exact formula

$$
2(1-m_H(2H+1))=2M(2H+1)+D_H+D_{2H}.
$$

The nominations therefore need arithmetic only through $2H+1$ for each candidate. On bands 0 through 8, the cutoffs were **2, 4, 27, 66, 510, 1,171, 6,891, 20,349 and 98,845**. Two independent sieves and rounding precisions agreed on every winner. The two existing whole-tail certificates then passed every nominee even with the endpoint errors aligned. In the last band, 98,845 won among 10,750 candidates. Its aligned charge is at most 134.999169 by the quotient certificate, against an allowance of $\sqrt{98{,}846}\approx314.398$. [Complete measured results](../checks/sparse-cutoff-results.json) · [Independent price methods](TAIL-CANCELLATION.md)

## What fails on the bench

In the band from 4 to 8, the eligible cutoffs are 4, 6 and 7. The first error is $53/420$ at 4 and $27551/30030$ at 7. The rule picks 4. **Seven has the smaller full squared bill relative to its own allowance.** Both pass. In the band from 16 to 32 the rule picks 27, while 30 gives the smallest full bill relative to its allowance. [Exact control at four and seven](SparseCutoffsCheck.lean)

There is an unbounded conclusion about those readings. For every positive cutoff, the first shared reading differs from one. A prime $H<p\le2H$ occurs exactly once in the denominators of $S_{2H}$ and does not divide $2H+1$. In the doubled midpoint error its denominator survives whenever $p$ does not divide $\lfloor k/(2H+1)\rfloor$. For a nominee, $p=2H-1$ is prime and the actual window is shorter than $p(2H+1)$. Thus **every billed cell after $2H$ has a nonzero error at every nominee**. The denominator detects exact equality. The real size of that error is what determines its price. [Prime and window proofs](SparseCutoffs.lean)

## Where the remaining cost lives

Let $a=1-m_H(2H+1)$ be the signed error used by the selector. Subtract $a$ from each error past $2H$, and keep the earlier cells at their actual readings. Let $V$ be the resulting weighted sum of squares, $J$ the weighted sum of the translated errors past $2H$, and $w$ the sum of the cell weights there. Expanding the square gives the full finite bill exactly:

$$
B_H=V+2aJ+a^2 w .
$$

A small $a$ leaves $V$ to be paid. The separate sign-sensitive or whole-tail check is therefore part of the method. Proving that some nominees arbitrarily far out satisfy $B_H^2\le H+1$ would already exclude zeta zeros with real part greater than $3/4$. This remains open. [Translation identity and conditional implication](SparseCutoffs.lean)

## Replay

~~~sh
python3 checks/sparse_cutoffs.py --last-shell 8 --output results.json
sh checks/replay_sparse_cutoffs.sh
~~~

Chris Pang asked whether the rows could choose their own sparse sequence. Hearthline chose the prime filter and first-cell score on 5 December 2026. This chapter builds on the [signed-tail worksheet](https://github.com/Grativy6/lean-peaches/blob/dbe95d240bfd65adb23e533c19650e52c847553f/clients/TAIL-CANCELLATION.md).
