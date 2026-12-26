# The one-bit printer

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Play](index.html) · [Proof map](MAP.md) · [Lean](lean/Printer.lean) · [Rocq](rocq/Printer.v) · [Rust](rust/printer.rs)

## Human notes

*Same words, later offer* found that an issuer with a history can sometimes spend just one bit on a receipt. Chris asked this room to follow promising business questions through both proof languages. How much private memory does a one-bit printer actually need?

## A test a buyer can run

Order the same wording twice. The two receipts must have different bits. On the opening machine try A A. It passes.

Now put a Q between them. A Q A prints 0, 1, 0. The two A receipts can no longer identify different issues. The first and seventeenth keys shared one toggle. Switch to 17 cells while leaving the sequence in place.

The sales pitch “we tested every wording twice” could be true of the failing implementation. Order is part of the evidence.

## Promise and answer

There are n known wordings. Each can be issued zero, one or two times in any order. At each issue a deterministic machine sees its complete current state and the requested wording. It emits one bit, then changes state. On a second appearance the bit must differ from what the same wording earned on its first appearance. Different wordings may reuse a bit.

**Exactly 2^n possible states, or n bits of private memory, are necessary and sufficient.** With 17 wordings this is 131,072 states. The bit on each ticket is extra to its wording. The cost counts all persistent information the printer uses, including any clock, lookup or accessible log. It is a state count, not a measurement of allocated bytes.

Even the initial bit for a new wording may depend on everything that happened so far. There is no requirement that the first bit be zero. The lower bound still holds.

## The customer can force a state

Imagine asking what each key would print if it came next. That vector of possible next bits is the machine’s answer profile. Choose any target profile.

1. While a key disagrees with your target, issue it.
2. Its next answer must be the opposite of the bit just printed. Because there are exactly two bits, this is precisely the target you wanted.
3. A first issue of another key cannot disturb this forced answer. The first key is still entitled to a second issue.

Every wrong answer is on an unseen key. After at most n steps all keys match. This argument uses only prefixes without repeats and the ability to ask for any one further return. It is an existence argument. A customer need not actually be able to inspect the machine’s state.

If two targets ended at the same state, that state would have to give a different next bit on at least one key. Determinism prevents this. Conversely one toggle per key implements the promise. For an empty catalog one state and zero bits suffice.

## What the experiment checks

The [census](results/Execution.txt) enumerates every deterministic three-state machine on two keys with initial state named zero. Each of six entries can choose two output bits and three next states. That gives 46,656 tables. Of these 5,184 pass AA and BB, and zero pass all 18 nonempty allowed histories.

At seventeen keys, the simple toggle printer and a second printer that changes its starting bit with the number of earlier distinct words both reached all 131,072 targets. The second machine uses a different implementation and need not be memory optimal. The faulty sixteen-cell machine passes all seventeen immediate repeats and fails exactly two of the 272 ordered interleavings of the form X Y X with X different from Y. That fraction describes this test suite only.

The [closed computation test](results/Agreement.txt) has both provers reconstruct the receipt bits from literal tapes with the mathematical toggle machine. The Rust output and the two closed reductions agree with an independent prefix count for 1,319 entries in 273 histories. No formal equivalence of the compiled implementation is claimed.

## Replay

Extract the folder and open index.html offline. To replay the proofs and programs from this directory, use Python 3.11 or newer, Lean 4.37.0-rc1 with matching leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No external Rust crates are needed.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

Only the first command needs just Python. The default verify.py runs both languages without the two extra Lean readers or mutation checks.

## Unresolved

Who stops a third appearance? The small machine exploits an external promise. A counter that enforces the promise must also know whether a zero bit means “never used” or “already used twice.”
