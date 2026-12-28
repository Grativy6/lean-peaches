# Late leads

[#001](../../../../peachedex/guide/001.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many test worlds make a constant action meaningful? Can the same worlds certify two different readers agree?**

Eight independently variable Boolean leads. The visible history is held fixed. Arbitrary one-bit actions on at most two fixed lead positions per reader. The constant test also covers local two-bit certificates.

[Python](check.py) · Enumerate the complete 256-byte behavior. Use output signatures to test candidate columns and count mutually compatible groups. Run the unchanged scanner audit.

[Rust](reader.rs) · Classify reader names algebraically, compute bit-packed responses and test compatibility by connected components of sampled view graphs.

**Shared inputs** · Eight-lead input domain, pair conventions, two proposed test schedules, definition of an early action and the ten-run reduction described in TEN.md.

**Match** · Six trials force constancy but leave 876 pairs tied. Five further trials distinguish all 298 functions. A different pair chosen per input invalidates that last transfer.

The paired proofs establish the six-run minimum, eleven-run sufficiency, handoff rules and controls. Excluding ten uses a human reduction and finite two-program checks. No physical instrument is certified.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py late-leads
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
