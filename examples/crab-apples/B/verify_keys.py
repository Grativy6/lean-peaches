"""Challenge the shared input for #116 without changing any study file."""
from collections import Counter
from pathlib import Path
import re
import orchard


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def assignments(rows):
    return Counter(n for start, width in rows for n in range(start, 16384, 1 << width))


def main():
    root = Path(__file__).resolve().parents[3]
    source = root / "examples/pairs/first/room-b/four-readings/common/FourReadings.terms"
    stripe = root / "examples/warning-lab/work/room-a-stripes/StripeTable.lean"
    names = sorted((int(a), int(w)) for a, w in re.findall(r"put (\d+) (\d+)", source.read_text(encoding="utf8")))
    actual = sorted((a, w) for w, addresses in orchard.KEYS.items() for a in addresses)
    need(names == actual and len(names) == 29, "29-key reader")
    table = [tuple(map(int, x)) for x in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+),", stripe.read_text(encoding="utf8"))]
    need(len(table) == 21 and table == orchard.TABLE, "21-key reader")
    need((571, 11) in names and (1595, 11) in names, "control setup")
    wider = [(a, 10 if a == 571 else w) for a, w in names]
    correct, changed = map(assignments, (names, wider))
    need(set(correct) == set(changed) == orchard.screen and len(correct) == 975, "union")
    need(max(correct.values()) == 1 and sum(changed.values()) == 983, "multiplicity")
    overlap = sorted(x for x, count in changed.items() if count > 1)
    need(overlap == list(range(1595, 16384, 2048)), "locations")
    print("PASS exact inputs from both study definitions. 16,384 membership decisions unchanged.")
    print("PASS widening 571 gives 983 assignments at 975 positions. Repeated positions:", *overlap)


if __name__ == "__main__":
    main()
