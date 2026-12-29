# Thirty chords · scope and checks

[Question and derivation](README.md) · [Parent guide](../MAP.md) · [Return](../returns/036.json) · [Proof-reader output](verification.txt)

## Human notes

28 December 2026 · Christopher D. Pang and Hearthline. The comparison and strengthening of #036 grew from a failed numerical prediction. It retains the original question and number.

The [Lean](Thirty.lean) and [Rocq](Thirty.v) definitions count length-two chords using the five squared-length classes in the [derivation](README.md). The two proofs establish the classification for every positive real parameter under those definitions. The derivation from coordinates is a hand argument. The numerical readers test that derivation on 25 specified settings.

| Name | What crosses |
| --- | --- |
| twin_ratio | The inverse golden ratio equals φ − 1. |
| plus_root | The positive root of x² = x + 1 is φ. |
| two_polynomials | Thirty length-two chords require and suffice for either quadratic equation. |
| thirty_iff | Exactly φ and 1/φ have that count. |
| edges_iff | Adding the shortest-chord comparison selects precisely φ. |

Run [check_chords.py](check_chords.py) on Linux with Python, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Stdlib and rocqchk on PATH. Set LEAN_PATH to the compiled Mathlib checkout at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 and its dependencies. Run the commands from this folder.

~~~sh
python3 -B check_chords.py
cd ../..
python3 -B check.py 36
~~~

Both Lean readers used the same export. The Lean reports list propext, Classical.choice and Quot.sound. Rocq’s standard real-number assumptions are printed explicitly. Both systems refused the attempted substitution of the statement without the reciprocal. That control detects a type mismatch, while the accepted equivalence supplies the mathematical conclusion.

## Unresolved

A matched pair of declarations does not prove that the primitive definitions have the same meaning. Check the five expressions on both sides.
