# Before the splitter, after the splitter

[Play the local fixture](index.html) · [Why the distinction matters](ARGUMENT.md) · [Replay](MAP.md)

**Decision for a reviewer** · Can this packet support a claim about the path’s shape if one answer may be wrong? Ask where a single error is allowed to enter. Write the answer down before reviewing the copy.

## A five-minute exercise

The files contain all thirteen print positions. Five x events appear once and four y events appear twice. Hyperbola is H, line is L, and ? is no stamp. A word lists every copy of Y1, then every copy of Y2. Keep the remaining values fixed. Run from this folder.

~~~sh
python3 -B ticket.py 13 LLHH --source --compare examples/shared.json
python3 -B ticket.py 13 LLHH --compare examples/separate.json
python3 -B ticket.py 13 LHHH --compare examples/single.json
~~~

1. The [shared original](examples/shared.json) permits one bad original per account, copied without further changes. Both histories fit.
2. The [separate slots](examples/separate.json) preserve all thirteen received values. Applying the one-slot rule now leaves both example histories outside the allowance.
3. The [one bad print](examples/single.json) gives one fault on the reference side. All admissible explanations are hyperbolic under the twelve-place model.

Keep the second question and feed it the first receipt. The command should exit 2. The independent copy of the question matters.

~~~sh
python3 -B ticket.py 13 LLHH --compare examples/shared.json
~~~

The receiver selects the scope through the command line. The checker recomputes each column and compares the full typed report. Exit 0 confirms report agreement even when the modeled decision is unresolved. The checker [reuses B57’s strict comparison](../the-lost-slip/lostmail.py). A shared mistake before both inputs were sealed would be invisible here too.
