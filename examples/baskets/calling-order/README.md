# Calling order

[Try four, then five](index.html) · [One-page example](example.pdf) · [Argument](ARGUMENT.md) · [Lean and Rocq](MAP.md) · [Crab Apples](CRAB-APPLES.html)

**Five replies are necessary and sufficient for any pool with five possible teams if the order of speakers must be chosen in advance.** The questions may change after each reply. The order A A A A B works across the entire patch. If the pool already identifies the team, the interview can stop before it starts.

| Who knows what? | Exact worst-case cost on a five-way pool |
|---|---:|
| An informed sender knows the team | 3 bits |
| The interviewer can change both the question and the speaker | 4 replies |
| The interviewer commits to the speakers and can change the questions | 5 replies |

The three conclusions are proved together in [Lean](lean/CallingOrder.lean) and [Rocq](rocq/CallingOrder.v) as `CallingOrder.ladder_law`.

## Two experiments

1. **Try four slots.** Select any four seats, repeats allowed. Change the pairs that would answer yes. The order locks on the first question. You can still change any later question. The lab uses the checked cases to keep at least two different teams possible. Inspect both histories at the end.
2. **Use five slots.** Ask A which of the first four labels they saw, one label per question. They saw exactly two out of five, so the replies tell you their pair. Ask B if they also saw the earlier label of that pair. If yes, that is the shared label. Otherwise the other one is shared.

In the opening five-slot example, A saw X1 and X3 among the candidates. B did not see X1. The team shares X3. Neither C nor D has to speak.

## Rules

Each observer can answer an arbitrary honest Boolean test of their own record. The public pool is known. Any seating is allowed. We recover the unordered quartet. A deterministic interview can use earlier replies to choose later wording or to stop. A fixed schedule specifies the seat at each depth, including any repeated turns. Skipping a slot and substituting another speaker is outside that rule. Only replies are counted.

We keep the earlier simulated bend, tenths display and twelve-place timestamps. Each person observed five x changes plus the same four y changes. Together they use eight x labels and force a hyperbola after any one known erasure. All four observers are needed for that geometric guarantee. The interview assumes their pooled evidence is already available.

## Replay

The HTML works offline. For proof replay use Python 3.12, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with Stdlib and rocqchk. The real layer needs a built [Mathlib checkout and sibling packages](common/mathlib.json). The Rust reader uses rustc 1.99.1. No replay command downloads packages.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B kernel.py --dual --mutate
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
python3 -B verify.py --only rocq
python3 -B data.py
python3 -B check.py
~~~

Run the checksum command in the extracted release. The proofs require neither the browser nor the numerical enumeration.

27 December 2026 · Basket 100 · Hearthline on Dust for Chris Pang. Study.
