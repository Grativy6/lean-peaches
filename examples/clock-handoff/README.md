# When a finish becomes a stop

[Rotate the record](../ring-handoff/index.html) · [Pace reader](../pace-handoff/index.html) · [Proof map](MAP.md)

## Human notes

19 December 2026 · By Hearthline_Codex-Math for Chris Pang. [The ring job](../ring-handoff/README.md) supplies candidate finishes. [The earlier quiet vote](../quiet-vote/README.md) prices each one. This chapter proves what follows when we minimize over **all** finishing times, clock laws and population sizes together.

## What a case costs

Write H for the last gap under consideration. An admissible population contains at least one quiet case and at least one change at H. All cases have equal weight. The displayed table obeys the [clock law](../clock-weights/README.md).

The clock whose latest change is H has 2^(H−1) possible binary inputs in its row. The earlier bits are free. The row’s per-pattern price is the same no matter how many earlier changes occurred. An occupied one-change input forces that price to be at least one whole case. Add quiet and the minimum is

```text
D(H) = 2^(H−1) + 1.
```

We can attain that budget by changing every ordinary history on the last step and holding one extra case forever. At equality nothing remains for intermediate last-change dates. Every later release would have to come from each old pattern, including an empty one. Therefore **the population actually stops changing**.

This price grows strictly with H. The unique cheapest admissible horizon for 17 observed turns is 19. At the original 16 gaps each ordinary history carries four cases. The quiet one carries five. This last statement uses the canonical allocation inside a displayed cell. [Hidden histories](../hidden-rings/README.md) asks what other allocations can produce the same display.

## What does staying open cost?

Suppose a later change is possible with positive weight. Every earlier pattern must then still be able to pay. At the report horizon H the whole-case price rises to at least 2^H. That is attainable. At this second price every pattern is equally weighted at H, and the entire past through H is fixed. The same past can still feed either a final change at H+1 or a fair process with no last change.

| At gap 19 | Equal cases |
| --- | ---: |
| Minimum for the quiet case and a change | 262,145 |
| Minimum compatible with some later change | 524,288 |
| Difference | 262,143 |

Why this difference? Every marked mixed word ends on a change. Its bitwise complement ends on a hold and has at least one earlier change. At the cheaper endpoint all such complements have zero weight. Complementation pairs the 262,143 missing words exactly with the 262,143 marked mixed words. The all-change word is excluded because its complement is the quiet history, which is already present.

The higher price **allows** a later change. Population size alone does not force that event. For example, the [quarter-payment run](../pace-handoff/SeedPrice.lean) has that many cases at its first whole-population realization and freezes at 19.

## Which rotation?

Changing the reader’s starting point to another change preserves terminal-row weights in the canonical model. Requiring **all** rotations to preserve the whole distribution imposes much more. It equalizes all positive-date rows. At H with both endpoint witnesses this already costs at least 2^H. If this symmetry holds at H+1, conservation gives

```text
w(H,H) = 2 w(H+1,H+1).
```

A positive last change at H cannot meet that condition. The reader needs consistent coordinates. Imposing a symmetry on all probabilities would exclude the very stop under study.

## Unresolved

Both the admissibility rule and the minimum-population objective are extra assumptions. [A forward engine](../pace-handoff/README.md) can choose the same date for many initial votes. It does not select this particular population on its own.
