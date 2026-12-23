# Seventeen slots

[Open Claim Window](index.html) · [Proof in words](ARGUMENT.md) · [The two size comparisons](ESTIMATES.md) · [Lean map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. This chapter counts how many hits an entire infinite search can contain. All files are local.

## The question

There are n labeled runs. A fixed-width report names the exact subset of changes if at most k runs changed. Larger subsets, if possible, all share one overflow warning. A **hit** is a row where adding that answer increases the minimum width by one bit. This happens precisely when n > k and the number of legal answers is a power of two.

At n = 2k + 1 each subset pairs with its complement and exactly half the subsets are legal. This is always a hit. Can it happen again?

## The strongest checked bounds here

| Swap allowance | First hit | Only hit below this many runs in the proof used here | Total hits over all natural run counts | Low input bits that distinguish any additional hits |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 33 | 2^1,048,572 | 1 to 17 | 4 |
| 18 | 37 | 2^1,048,578 | 1 to 19 | 8 |
| 20 | 41 | 2^262,146 | 1 to 21 | 8 |

[Totals](Totals.lean) proves all three bounds on the actual sets defined with ordinary binomial coefficients, including finiteness and a positive lower bound. The earlier larger sixteen-swap search is unnecessary for this result. The twenty-swap finite interval is new to this study.

The open slots could all be empty. The suffix lengths above suffice to distinguish different additional hits. They do not identify which slots are occupied or how to find the corresponding run counts.

## Two cutoffs for every k from sixteen up

Let c = k(⌊log₂ k⌋ + 2). These statements work without a supplied list of branches, including for odd allowances.

| Starting row | Maximum number of hits from that row onward |
| --- | ---: |
| 2^U with U = 33k(c + k) | 2k |
| 2^V with V = 8((13k + 1)(c + 2) + 2) | k |

The first coefficient 33 is the least integer that works in the particular sufficient inequality in [UniformScale](UniformScale.lean). Other proofs could yield better cutoffs. [GlobalCount](GlobalCount.lean) combines the first result with the earlier short-band count to give a finite numerical upper bound on the whole list using k alone. Where we know the early hits explicitly, the later cutoff is more useful.

## Three experiments

1. At **16**, the initial display requires 32 zeros in the legal count. Row 33 fills exactly 2³² labels. Press **One bit past**. The least matching row jumps to 68,719,476,769. Its count has a nontrivial odd factor.
2. At **18**, look at the two starting ends 37 and 933 modulo 1,024. They agree through seven bits. The eighth separates them. Changing the required output precision refines each branch independently.
3. At **20**, open the two rows that passed the first filter. Both are mistaken for possible powers of two by a 17-bit remainder test. Their remainders 37 and 0 modulo 127 eliminate them. The exact counts are readable under each example.

The reader's end classes come from an alternative proof using binary roots. The general argument forces enough algebraic structure directly from one hypothetical late hit. The two routes share the size comparisons and the original counting contract.

## Unresolved

Finiteness, an upper bound on the number of hits, and an upper bound on their positions are separate conclusions. We have the first two for k ≥ 16. No second hit is known here for k ≥ 4, and the general claim that none exists remains open. In particular, no proof here rules out a single distant extra hit at sixteen, eighteen or twenty swaps.
