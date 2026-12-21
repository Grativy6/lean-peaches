"""Check the published study inventory and saved search counts using Python alone."""
from pathlib import Path
import csv
import hashlib

ROOT = Path(__file__).resolve().parent.parent
EX = ROOT / 'examples'
GROUPS = ["address-privacy","clock-handoff","clock-pocket","clock-residue","clock-weights","collision-ring","hidden-rings","monotone-records","pace-handoff","pulse-observers","quiet-vote","ring-handoff","shorter-reader"]
EDGES = ['nine', 'turn', 'hinge', 'twelve']


def check(path, base):
    found = set()
    for line in path.read_text(encoding='utf8').splitlines():
        digest, rel = line.split(maxsplit=1)
        file = (base / rel).resolve()
        if not file.is_relative_to(base.resolve()) or file in found:
            raise ValueError(f'Unexpected path in {path.name}: {rel}')
        if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f'Changed file: {rel}')
        found.add(file)
    if not found:
        raise ValueError(f'Empty source list: {path.name}')
    return found


def inventory(name):
    return check(ROOT / 'checkpoints' / (name + '.sources.sha256'), ROOT)


def main():
    overview = inventory('orchard-studies')
    geometry = inventory('common-edge-bounds')
    for name in GROUPS + ['room-b']:
        if not inventory(name) <= overview:
            raise ValueError(f'Incomplete study list for {name}')
    for name in EDGES:
        base = EX / 'arrows' / name
        if not check(base / 'SHA256SUMS', base) <= geometry:
            raise ValueError(f'Incomplete proof list for {name}')
    for tag, size in [('pace-handoff', 67), ('hidden-rings', 21)]:
        if len(check(EX / tag / 'room-b.sha256', EX / 'room-b')) != size:
            raise ValueError(f'Incomplete dependency inventory in {tag}')
    patterns = EX / 'arrows/hinge/remaining.csv'
    with patterns.open(encoding='utf8', newline='') as stream:
        rows = list(csv.reader(stream))[1:]
    if len(rows) != 32 or len(set(map(tuple, rows))) != 32:
        raise ValueError('Expected 32 different pattern rows')
    print('Matched 13 studies, clock dependencies and four arrow follow-ups.')
    for method, expected in [('ranges', 1277916434), ('direct', 1190954870)]:
        path = EX / 'arrows/twelve' / (method + '.log')
        data = [list(map(int, s.split()[:8])) for s in path.read_text().splitlines() if s]
        if [r[0] for r in data] != list(range(1,33)):
            raise ValueError(f'{method} has an incomplete case list')
        for i, shifts, boxes, depth, order, tetra, octa, unresolved in data:
            if not (0 < shifts <= 32 and 12 <= depth <= 56 and min(order, tetra, octa) >= 0
                    and unresolved == 0 and boxes == 2*(order + tetra + octa) - 4096):
                raise ValueError(f'{method} has an inconsistent count in row {i}')
        if sum(r[2] for r in data) != expected:
            raise ValueError(f'{method} visited a different number of boxes')
        print(f'{method} saved counts agree for all 32 cases, {expected:,} boxes, none unresolved.')
    print('For full enumeration and Lean replay, see examples/ORCHARD.md.')


if __name__ == '__main__':
    main()
