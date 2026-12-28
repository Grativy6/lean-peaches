# One report

[#025](../../../../peachedex/guide/025.md) · [#023](../../../../peachedex/guide/023.md) · [#151](../../../../peachedex/guide/151.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**What does this particular collection of overlapping count ranges force about the route and every switch?**

One common binary setting. Each section is contiguous and gives every integer between its bounds. All choices of up to three distinct sections through five switches, with separate repeat and boundary checks.

[Python](check.py) · Filter all actual switch strings by the reports. Compare each attainable section count with the full interval and check every constructed whole total against the surviving settings.

[Rust](reader.rs) · Create the two directed bounds per report. Close the signed distances and detect a negative cycle. Extract the sharp endpoints and earliest and latest routes.

**Shared inputs** · Same numbered cuts, inclusive bounds, one setting throughout and a crossing as a swap. No error model outside the stated intervals.

**Match** · Counts 3 and 3 force the top track yet allow two settings. Counts 3 and 0 contradict each other. Counts 1 and 1 permit both tracks.

A gap inside a reported set or noncontiguous groups can defeat interval filling. A contradiction alone does not identify the faulty report.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py one-report
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
