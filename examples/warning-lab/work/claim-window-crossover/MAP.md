# From missing roots to fewer possible hits · Map

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Joined theorems](StripesToHits.lean) · [Inventory](JoinAudit.lean) · [Pins](pins.json) · [Verification](replayed.json).

The main room supplies Window.Roots.early_injection, the injection of sufficiently late hits into the binary root set. Room A supplies [the binary census bridge](../room-a-stripes/StripeRoots.lean), [the two-class rule](../room-a-stripes/StripeRule.lean) and [the table](../room-a-stripes/StripeTable.lean). The proof imports both sides directly. Room A’s 13 application files are held at the bytes used by this build. Later changes in the other room do not update this record.

## Replay

Use Python 3.11 or newer with [Lean](lean-toolchain) and the [Mathlib pin](lakefile.toml), including built dependencies on LEAN_PATH. The [runner](check.py) uses its own fresh build directory. Earlier modules are shared, including 13 files in the adjacent stripe study.

```sh
python3 -B check.py --compile-only
python3 -B check.py
```

Full replay additionally requires leanexport, leanchecker and lean4lean. Two readers check one shared proof export. No arithmetic script is a proof input.

## Unresolved

Each theorem names the exact range it covers. The transfer cannot assert that a potential place is occupied. The generic statement accepts any certified gap, leaving larger-loss research to the ongoing stripe study.
