# Engineering exercise · keep the disagreement visible

[Try the handoff](index.html) · [Trial results](README.md) · [File comparison](handoff_check.py)

## Five-minute check

Run these commands from the study directory with Python 3.12. Both files describe ticket VKU at v5/j55. The expected inventory is the trusted sender-side view for this exercise.

~~~sh
python3 -B handoff_check.py examples/expected.json examples/received.json
python3 -B handoff_check.py examples/expected.json examples/expected.json
python3 -B decisions.py VKU
~~~

The first command intentionally exits 1, flagging R142 as missing. Run the second separately if your shell stops on nonzero exit. The same log L786 in both packets says there were two launches. In the full packet, R142 claims the two are the same. That calls for a dispute. The shorter packet removes the conflict from view. A downstream reviewer can ask for the missing evidence but cannot reconstruct the disagreement.

## Use your own pair

Prepare two JSON files like the [expected](examples/expected.json) and [received](examples/received.json) examples. Each has exactly three fields. Use the same case label and fully specified scope on both sides. Map distinct evidence IDs to nonempty text or externally checked fingerprints. Grant access separately. Someone with the authority to inspect the original should select and freeze the expected inventory before export.

The comparator checks exact equality, including scope, additions, removals and changes under the same ID. Exit 0 means the two inventories are equal, 1 means review and 2 means an input error. The JSON output reports differences by ID, so run it where those IDs are permitted. The program cannot authenticate either input, judge what was omitted before sealing, or decide whether some underlying fact is true. Using the same damaged copy for both sides returns equal by design.

## The useful next question

Which evidence is expensive to lose even when retaining it does not increase the number of complete reviews? Decide that with the affected people before choosing an allocation rule.
