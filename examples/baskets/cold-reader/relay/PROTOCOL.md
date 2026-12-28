# A short handoff · follow-up 02

27 December 2026 · fixed after observing the first trial’s ceiling, before dispatching new readers. This is a separate exploratory question. Keeping the first comparison intact is part of the experiment.

## What gets tested

Use the two matched synthetic engineering blocks from pilot 01. For each, one fresh agent reads the plain text handoff and one fresh agent reads the structured one. Randomize new packet codes. Balance which format is dispatched first. Each archivist can retain at most three unchanged item references per ticket. Ticket name, current revision/register, scores, declared path and the immediately previous revision of that register are free. No free-text summaries. Prioritize current in-scope comparisons and launch observations, then the prior revision’s launch observation, then its comparisons. Ties break by ID. A display copy carries no new observation.

A mechanical handoff forwards exactly those referenced items in original source order. An isolated successor per archivist receives a neutral packet in the same format for everyone. Each successor reviews both the current and prior revision independently from the retained evidence. The successors receive no earlier answers, format label, key or hints. They apply the same filing, independent observation and action rules as pilot 01. Omitting an item means it is unavailable, including for the successor’s evidence IDs. The source can contain newer, unrelated or stale material. The scope identifies the target exactly.

## What counts

Two blocks per arm, 12 tickets per block, two decisions per ticket. Same session configuration and single packet read as the first trial. Capture the first response. Invalid selections (nonexistent ID, duplicate, over budget, malformed or missing row) carry no evidence and count as writer failures. Extra responses are logged. Normalize letter case and order of IDs. Same row scoring as the first trial for the successor.

Report separately the writer’s exact selections, the proportion of full source decisions supported by retained evidence, the successor’s exact answers relative to the actual packet and the end-to-end exact answers relative to the full source. Flag any release unsupported by the original. Report source rows that cannot all be carried together at this budget separately from avoidable losses. A full-source comparison requires every cited in-scope R and L item. Two distinct scopes use disjoint IDs. No codewords or reconstruction of discarded items are in this channel. The limit is in references per ticket, not bits or model tokens.

This test measures presentation during selection and what survives a constrained relay. It cannot establish a universal ranking or a memory improvement inside a model. Same cases as pilot 01, different readers, no pooling of the comparisons.
