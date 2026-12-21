# The cost of a follow-up

[Try the 256 questions](index.html) · [Proof map and replay](MAP.md) · [Test data](atlas.json)

[Next experiment · What is a private bit worth?](credit.html) · [The credit and memory theorems](CREDIT.md)

**Two histories deserve the same public Yes. Can the instrument avoid learning which one happened?** Sometimes it has to tell them apart to afford the answer.

This chapter starts at pulse 17 of a small model. We can give it eight kinds of history and vary its physical errors continuously. Our reader sees only the final level. At each step it asks whether the level exceeds one real mark, paying for that comparison. We count the number of rounds, the bill and the internal distinctions separately.

## Start with Yes

The [opening example](index.html) asks for a Yes if both releases happened with the smaller drops, or if 16 alone skipped. All other cases should give No.

In order of increasing level the experiment has five distinguishable cases.

| Cell | Skip pattern | Source | Requested answer | One paid path |
|---|---|---|---|---|
| A | 15 only | Either | No | 00 |
| B | Neither | Larger drops | No | 00 |
| C | Neither | Smaller drops | Yes | 01 |
| D | 16 only | Either | Yes | 10 |
| E | Both | Either | No | 11 |

The path first asks whether the level exceeds 0.7. On the low side it compares against 0.41762375. On the high side it compares against 1.0255. A right turn is 1.

Both C and D get Yes. Even so, **every funded reader must send C and D down different paths**. Otherwise their common path would need both the precise B–C comparison and the D–E comparison. Together those tests cost more than the battery can supply. This is a restriction on private computation as well as price. [MustAsk.extra_bit](MustAsk.lean) uses actual allowed witnesses at both gaps.

Flip only the answer for A. The resulting question, `10110`, has four runs of constant public answers. The price constraint forces all five cells apart internally, so two rounds no longer suffice. The [three-round lower bound](Atlas.lean) holds for every funded tree.

## Exact classification

The reader must be right for all allowed opening and closing errors at the stated single-test clearance. A fixed list asks all its questions regardless of earlier answers. A branching reader chooses the next mark and fee from the bits seen so far. Either can compute an arbitrary output from its answers.

1. **First ask whether the answer survives the observation.** For any of the three patterns with at least one skip, both sources must require the same answer. Even their nominal levels are too close to pay for the first comparison that would separate them. Once this test passes, the requested answer is a function of the five cells. [Branching.classification](Branching.lean) proves this criterion in both directions for arbitrary answer types.
2. **A fixed list has a second restriction.** It must give B and C the same answer, or give D and E the same answer. The B–C comparison costs more than 0.62381 pJ and the D–E comparison costs more than 0.00661 pJ. They require different marks, yet the smallest battery holds less than 0.62535 pJ. [Menus.classification](Menus.lean) also constructs the two sufficient menus.
3. **To minimize a branching reader, mark the boundaries where the answer changes.** If both B–C and D–E are marked, also mark C–D. Let $k$ count the resulting marks. Exactly $k$ internal questions and $k+1$ distinct paths suffice. The minimum worst-case number of rounds is the least $d$ with $2^d\ge k+1$. [DepthBound.optimal](DepthBound.lean) proves both minima at once. [Execute.minimal_trace](Execute.lean) shows that the chosen reader adds no avoidable boundary.

For a yes-or-no output, eight histories give 256 truth tables. Exactly 32 work with branching. Of those, 24 also work as fixed lists. Four require an extra internal distinction. Of the 32, the numbers needing zero, one, two and three rounds are 2, 8, 18 and 4. [Atlas.lean](Atlas.lean) connects all 32 five-bit words to the eight input histories.

## Who sees the path?

Suppose we report the source only when both releases occurred. Otherwise report **withheld**. This three-valued result can be published with the same bill and the same number of questions on every path. It is the finest affordable answer that treats all skip patterns alike at each source. If the result must also hide even the fact of a skip from someone who knows the source, every affordable result becomes constant. See [PublicAnswer.lean](PublicAnswer.lean).

The internal bit list is a different observation. On a run known to include a skip, anyone who knows the reader and sees that list can determine whether 16 skipped whenever the reader distinguishes B from C. All threshold paths respect the order of the line. The two single-skip cases sit on opposite sides of the ordinary readings. [PublicTrail.extract](PublicTrail.lean) gives a decoder from the path. It needs a known reference path. [PublicTrail.tight](PublicTrail.lean) gives a reader whose entire path on skipped runs reveals exactly that one distinction.

[SameFees.lean](SameFees.lean) goes further on a different channel. Every affordable answer can be computed with the same sequence of three charges on all inputs. Varying the last mark lets the reader respond to the first answer while keeping the charges fixed. This does not hide the mark itself, the raw bit list, the final level or the energy left in the battery.

## The apparatus

The two hypothetical fractional drops are $(1-q^2)/(2q)-68$ with $q=0.0072973525643\pm0.0000000000011$. Begin empty. Each incoming balance is the latest drop plus 0.99940925 times the preceding level. An enabled release removes $\min(1,25\max(0,u-t))$ at incoming level $u$ and onset $t$ within one part per billion of 1. A positive release allows a signed closing error of at most half a part per billion. An explicit skip at 15 or 16 keeps the entire incoming balance. The model allows headroom and at most one release per pulse. It observes events, with no inference about a person's intention.

Each pulse supplies 68 guaranteed units. Active releases spend three units opening and one closing. One unit is $0.081871057880\times0.0072973525632$ pJ. Unspent energy leaks at the same rate. Only prior savings fund the read. The tightest battery holds about 0.625347518 pJ. The final-level enclosures and actual payments come from [Tracks](prior/Tracks.lean) and [Payout](prior/Payout.lean).

A comparison at mark $t$ and input $x$ is certified if its nonnegative fee $E$ in pJ satisfies $E(x-t)^2\ge H$, with $H=2.32635^2\cdot1.380649\cdot10^{-11}\cdot300$. For nearest allowed levels separated by $g$, the best threshold needs $4H/g^2$. These are deterministic clearance requirements for each visited step. We assume each test leaves the level unchanged. The cost of control, arithmetic, storage, timing and reading the path is outside this bill. The instrument never reads its battery to infer its input. The chosen tree prices are sufficient and can exceed the minimum needed for their cuts.

## Unresolved

The local comparison certificate alone gives no end-to-end probability guarantee under an unspecified noise process. Alternative measurements, pooled samples, hidden records and different powers of observation change the question. A formal result about types of history does not authorize disclosure.
