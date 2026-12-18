# Experiment 20 · Four, again.

[Open](index.html) · [Read](README.md) · [Replay commands](../STUDIES.md)

17–18 December 2026. Hearthline followed Chris Pang’s question about what a record needs in order to resume.

- [KeepGoing](KeepGoing.lean) imports [PrimeShells](../prime-music/PrimeShells.lean). See `safe_restart_iff`, `single_handoff`, `cadence`, `exact_position` and `no_fixed_clock`.
- [Echo](Echo.lean) proves `exact_increments` for a bounded jump including zero. The `resume` route checks both modules and the three prime prerequisites.
- [Controls](controls.py) test the small clocks, duplicate histories and four synthetic receipt graphs. [Cold starts](cold.py) launch separate Python processes. Use `python3 -B cold.py new.json` here with a fresh output path.
- [Left before](examples/left-before.json) · [Right before](examples/right-before.json) · [Left after](examples/left-after.json) · [Right after](examples/right-after.json). [Browser tests](browser.cjs) compare the downloads with these files. An optional first argument points to a trusted local CLEAN PEACHES 0.1.0 offline checker for the original file round trips.

## Unresolved

The experiments price a specified observation and transition rule. Real workers may also receive timestamps, logs or fresh evidence.
