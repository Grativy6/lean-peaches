# One bit past the stop · basket 55

[Start](README.md) · [Chart](index.html) · [Counting argument](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s local forward workshop. This extends the total-first exercise to a component that takes a fixed number of leading bits. The inputs are synthetic ledger numbers.

## General laws

[Shared bodies](common/OnePast.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OnePast.lean) · [Rocq](rocq/OnePast.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Names with Law omitted | What was proved |
| --- | --- |
| Need, Head, Run | Minimum occupied headers and a contiguous construction meeting that bound. |
| Pair, Square, Price, Zero, Row | The pair count as a sum of squares, the exact optimum and the condition for a tie within one group. |
| Sharing, Necessary, Equal, Construction | Add the row prices, respecting the fact that different groups cannot share a header. All the minima are simultaneously attainable when they fit. |
| Exact, Private, Binary, Quiet | Necessary and sufficient conditions for a valid layout and for one with no additional within-group distinction. |
| Observation, Difference, Unavoidable | Every valid assignment of individual headers and endings induces an admissible table. Counting pairs by individual pages agrees with the table calculation. |
| Write, Width, NoSplit | Explicit page assignments attain the bound. Table-level feasibility and zero exposure both carry over to individual pages. |

In the general statements h is the number of headers, s is the number of possible endings and n counts nonempty groups. The binary corollaries use k observed bits out of b. Private and Quiet refer only to the absence of within-total distinctions under that exact observation. The 53 shared definition bodies include 22 laws. The Lean export included 52 pinned results. It passed two readers. Rocq checked 64 new declarations, including helpers. Eight changes failed per language. The common dictionaries and their interpretation remain inspectable.

## Previous sender and current observations

[Common bridge](link/Carry55.terms) · [Lean](link/Carry55.lean) · [Rocq](link/Carry55.v) · [Earlier terms](link/TotalFirst.terms) · [Bridge driver](bridge.py) · [Results](results/Bridge.txt)

The driver builds the [previous Rust sender](previous/stop.rs) and verifies every entry in [desk.csv](desk.csv). It regenerates the desk receipt and imports the calculations beside the total-first specification. Five additional results check the original layout, all 35 transmitted words, equal prefix readings at each declared stop, 48 unavoidable splits after three bits, and the change in feasibility from six to seven bits. Four changes failed per language.

## Execution checks

- [Rust reader](read.rs) · [Independent checker](check.py) · [Execution results](results/Execution.txt). The small occupancy search covered 2,325 requests. The second search tried all 48,371 injections of up to three groups of size one or two into full words of width zero through three and tested every initial width. Both builds also checked selected boundaries, all seven ways to split ten pages across two eight-place headers and 25 malformed requests.
- [Browser results](results/Browser.txt). Five offline screen widths. The desktop test selected all 145 pairs and checked 114 layout and read settings by comparing individual words. The page also exported all four sample files exactly.
- [Proof driver](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Concrete Lean](examples/Tables.lean) · [Concrete Rocq](examples/Tables.v) · [Log](results/Agreement.txt). Fourteen message tables and 74 audited declarations. Each prover rejected twelve changes including a correct total with the wrong group breakdown. The numerical claims distinguish an invalid layout from an infeasible request.
- [Receipt writer](certify.py) · [Input checks](check_receipt.py) · [Results](results/Receipt.txt). Four replays and 56 refusals. Changed input bytes, a different read length or altered saved proof files fail comparison. The generic proof begins with the mathematical assignments. These checks concern the tested implementations and inputs.

## Replay

Open the HTML directly. For complete verification use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 and its standard library plus rocqchk, and rustc 1.99.1. No outside Python packages or Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B bridge.py
~~~

[Recheck an individual file](README.md#replay-a-receipt). This path supports up to seven groups with up to 16 ledgers each, at most 40 ledgers total, full widths through seven bits and fixed reads through four bits.

The standalone reader compiles with `rustc --edition=2021 -O -C overflow-checks=true read.rs`. A price request gives full width, read length and comma-separated group sizes. A read request gives the same two widths and a semicolon-separated list of groups with comma-separated binary words. A dash denotes a zero-bit word.

~~~text
price 6 3 1,4,10,12,8
read 3 1 000,001,010,011;100,101,110,111
~~~

A successful quote gives the minimum header count, minimum separated pairs, total within-group pairs and the per-group minimums. An audit adds the observed header count, split count and per-group results. Overfull layouts, duplicate complete words, mixed totals and malformed input have different responses. Use up to 60 bits and 128 groups. Quotes allow up to a million ledgers per group. Direct observation accepts at most 4,096 words.

## Unresolved

Eight plus two keeps more pairs together than five plus five. What if the buyer must leave at least five possibilities for every ledger in the group? What is the smallest split count that can honor that promise?
