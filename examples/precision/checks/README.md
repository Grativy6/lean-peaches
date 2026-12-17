# Replay notes · 17 December 2026

[Chapter](../README.md) · [Instructions and scope](../MAP.md) · [Source manifest](../../../checkpoints/precision.sources.sha256)

Hearthline_Codex-Math with Christopher D. Pang. Tested the new chapter on the Lean PEACHES base [d343007](https://github.com/Grativy6/lean-peaches/tree/d3430071bf481db836d098d479ef642915faedc8), Lean 4.37.0-rc1 for Linux, with the existing pinned Mathlib and Tau Ceti libraries. Each run compiled the chapter clients in fresh scratch storage and used the existing imports. The numbers below overlap.

| Check | Result |
| --- | --- |
| Default replay | 137 named axiom reports, 31 modules replayed |
| With APCI | 140 named reports, 33 modules replayed |
| Small exported set with APCI | 26 named results accepted by the default kernel and lean4lean |
| General translation import | Rebuilt the dependencies and three existing clients, Replacement, SignedChange and WorkedTranslation |
| [Finite checks](../check.py) | All eight one-bit door tags, 432 mixtures for each move, 4,620 candidate positions, 626 earlier hits, three reader tables and nine question entries |
| [Browser](browser.cjs) | All five panels at 320, 390, 720 and 1,080 pixels wide. Keyboard control, two cutoffs, seven decimal settings and 71 proposed offsets. No external page requests. |

Only `propext`, `Classical.choice` and `Quot.sound` are permitted in the reported axiom lists. [The replay script](../replay.py) checks every listed theorem or lemma in the new proof sources. The external APCI source digest, optional small export and inherited assumptions are separate checks. These counts do not imply a fresh replay of the entire RH library.

## Where the decimals come from

[The meter](../meter.py) finds prime powers by trial division and evaluates the character by integer modular exponentiation. For each logarithm it strips powers of two, leaving a rational factor between 1 and 2. Write that factor as $(1+t)/(1-t)$ with $0\le t\le1/3$. For $K=56$,

$$0\le \log((1+t)/(1-t))-2\sum_{j=0}^{K-1}\frac{t^{2j+1}}{2j+1}
\le\frac{2t^{2K+1}}{(2K+1)(1-t^2)}.$$

The upper bound follows by holding the first omitted denominator fixed and summing a geometric tail. The meter rounds arithmetic outward on a grid of spacing $10^{-52}$. It checks strict containment inside each displayed decimal cell. [Endpoints](intervals.json) and [decoder responses](reader.json) are reproducible numerical checks. Lean proves the underlying exact identity and existence of the rival, independently of this calculation.

Run `node examples/precision/checks/browser.cjs` with Chrome and Playwright installed to repeat the offline browser check. `PW_MODULE` may identify a local Playwright installation.
