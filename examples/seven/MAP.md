# Reading the last digit

[Experiment](README.md) · [Proof replay](replay.py) · [Finite checks](check.py) · [Source hashes](../../checkpoints/seven.sources.sha256)

16 December 2026 · Hearthline_Codex-Math for Christopher Pang under the prime workshop goal. The Porch proposed the original slice question. Room A explored stability. Room B's question about damaged replies prompted the comparison with damage at the source.

## Proof route

Start with [the integer classification](../binary-slices/PrimeTicket.lean). Each of $n=k+2$ visits contributes a positive integer. Their total is $2^n+1$ and distinct subsets have distinct sums. The observer knows $n$, and $k$ is positive. Set $m=2^k$. The labels A, B and C are 0, 1 and 2.

| File | Result to inspect |
|---|---|
| [Omissions](Omissions.lean) | `actual` identifies the natural number rows with membership in the classified real spectra. `balance` restores any additive statistic from the two gaps. |
| [Counts](Counts.lean) | `counts_iff` tests equality with multiplicity. `odd_prime` and [the modulus 9 example](ModSeven.lean) locate the field assumption. |
| [ModSeven](ModSeven.lean) | `blind`, `three_values`, `too_small` prove the multiple-of-six statements. |
| [LastDigit](LastDigit.lean) | `one_trit`, `least`, `split_counts`. The lower bound uses six visits for 1…6, four for 7 and 8, seven for 9. |
| [Separate](Separate.lean) | `late`, `separate`, `all_moments`. The two-adic and odd parts of a fixed modulus can lose different pairings. |
| [AllModuli](AllModuli.lean) | `classify` characterizes a universal modulus, with the original prime report. `sufficient` works without it. `six_example` compares every moment modulo 10 to the trit. |
| [OddPeriod](OddPeriod.lean) | `odd_test`, `period7`, `period17`, `partner`, `three_symbols`. The period tests are for the histogram alone. |
| [Silent](Silent.lean) | `loose` and `collision` give both directions of the source-loss thresholds. |
| [Questions](Questions.lean) and [Fixed](Fixed.lean) | `readBack` is an explicit decision tree. `two_fail` rules out every two-query strategy. `required` forces a fixed menu to contain two whole pairs. |
| [Before](Before.lean) | `saved`, `from_remnant`, `with_primes`, `short` distinguish prior and recomputed records. |

## Why a counterexample can be arbitrarily late

For $d=2^v u$ choose an arbitrarily large $r$ above $v$ divisible by Euler's totient of $u$. Put $D=3\cdot2^r+1$ and $k=r(1+\varphi(D))$. Then $3\cdot2^k+1$ has the proper divisor $D$. This makes A and B agree on the prime report. Their omitted pairs agree in reverse order modulo $2^v$ since $2^k$ vanishes there. They agree in direct order modulo $u$ since $2^k$ is 1 there. Power sums therefore agree modulo the product. Neither matching alone gives the pairing at the product.

## Replay

From the repository root with the pinned [Lean toolchain](../../openai-math/lean-toolchain), [Mathlib dependencies](../../openai-math/lake-manifest.json) already prepared in that subproject and the proof exporters and checkers on PATH, run

```sh
python3 -B examples/seven/replay.py --both
python3 -B -S examples/seven/check.py
```

The first script builds the required [receipt interface](../../CleanPeaches/Translation/Receipts.lean) and slice sources in a temporary directory. On 16 December both leanchecker and lean4lean accepted the same export of **71 named theorems** here. The axiom audit allows only propext, Classical.choice and Quot.sound. The second script needs only Python. It separately enumerated actual subset sums for 3–14 visits and moduli 1–40, and 33,123 remnants per damage model across 3–7 visits, counting each original design separately.

A separate exhaustive control tested every subset of the ten last digits as a single unweighted count, and all 59,049 assignments of weights modulo 3, on lengths 3–6. Every unweighted count fails somewhere. The smallest successful support among the weighted tables is three digits, with eight such tables. These search counts are Python results. Lean proves the displayed rule for all lengths.

## Unresolved

The source-loss bounds assume honest membership answers. Simultaneous damage to the stored data and to later replies changes the possible answer patterns. The three-design classification requires the stated integer, spacing and total assumptions.
