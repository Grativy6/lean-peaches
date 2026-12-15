# A bit for whom?

[Try the triangle](triangle.html) · [Two sheets](README.md) · [Proof map](MAP.md)

**Two alternatives at every desk. No single yes or no that works across all desks.** Three primes give an example precise enough to draw.

Use the same dot counts as in the [two-prime experiment](README.md#draw-it-by-hand), now at 7, 11 and 19. The receiver has all three original rows and wants all three aligned rows. The positive source $d$ is at most $D$ and coprime to the three primes. Everyone knows the rules and limit. We count deterministic one-way messages. The sender’s access changes between experiments.

## Three lines

Each sign tells whether $d$ is a square at the prime in that position. Each sign triple represents one complete answer. Call three of them A = (+,−,−), B = (−,+,−), C = (−,−,+).

| Same original rows within each pair | Different aligned answers | Common $d^2$ modulo 1463 |
|---|---|---:|
| 29 and 48 | A and B | 841 |
| 72 and 61 | A and C | 795 |
| 108 and 101 | B and C | 1423 |

The original readings differ **between** lines. A sender who sees just the aligned answer has to assign the same bit to A wherever it appears. Separating A from B and A from C forces B and C to take the same bit. Adding 108 closes the triangle.

That is the entire lower bound. Any three pairs of answers arranged this way give the same obstruction, regardless of primes. More generally, when no reading needs three answers, draw one edge for each two-answer reading. An answer-only bit works exactly when the resulting graph can be colored with two colors. Reading off each color gives an encoder. A working encoder gives a coloring.

## A single shared clue buys seven more limits

Read original column $x=2$ at 11. If it contains exactly one dot, send the sign at 19. Otherwise send the sign at 7. The receiver knows the same column, so they know which question the incoming bit answers. No extra bit is sent for the choice. Making the column available to the sender in the first place is a separate cost and access decision.

| Admitted limit | Sender sees only aligned answer | Sender can also use original reading |
|---|---:|---:|
| 1 to 47 | 0 bits | 0 bits |
| 48 to 107 | 1 | 1 |
| 108 to 114 | 2 | 1 |
| 115 | 2 | 2 |

Through 107 compare the signs at 11 and 19. Through 114 the clue works. At 115 the sources 39, 94 and 115 have the **same** original reading and three different answers. No one-bit choice can separate all three, even for a sender with every fact. The signs at 11 and 19 suffice as a two-bit reply through 115.

[Triangle.lean](Triangle.lean) proves the exact one-bit boundaries for **every** natural limit. Both counterexamples persist at all higher limits. The two-bit upper bound is only asserted through 115. The first tie at 48 is from [direct counts](third.py). [Sheets.lean](Sheets.lean) connects the modular codes to equality of the original and aligned rows and proves the one-dot selector. The three-line drawing shows a sufficient obstruction. The verification covers all admitted sources.

## Replay

From the repository root with Python 3.10 or newer, run the first command. The second [replays the proof](README.md#replay) using the pinned Mathlib setup.

~~~sh
python3 -B examples/two-primes/third.py
python3 -B examples/two-primes/replay.py
~~~

The checker counts dots directly, independently computes square membership and searches all 256 bit assignments when a new tie appears until none works. To try the [CLEAN preview](https://github.com/Grativy6/clean-peaches/tree/main/pilots/disclosure), set `CLEAN` to your checkout. Replace 108 by 107 and 115 to see the two different transitions.

~~~sh
python3 -B examples/two-primes/third.py --board 108 | python3 -B "$CLEAN/reveal.py" - aligned --sensitive source
~~~

The source board contains the answers. It belongs to the person checking the design. Copying it to the recipient would change the experiment.

## Before the answer

[What does asking give away?](RETURN.md) turns the experiment around. If the sender already knows the signs, the question can reveal who called. A second visit can change that conclusion.

## Open

For other triples of primes, how often does a single existing column suffice to choose which bit to send? Does a shortest one-bit choice ever require inspecting more than one column?
