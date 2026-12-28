"""Compare two in-memory evidence inventories. Standalone, standard library, read only."""
import json
import sys
from pathlib import Path

def validate(record):
    if type(record) is not dict or set(record)!={'case','scope','evidence'}:
        raise ValueError('Expected case, scope and evidence')
    def named(s):
        return type(s) is str and bool(s.strip()) and s==s.strip()
    if not named(record['case']) or not named(record['scope']):
        raise ValueError('A nonempty case and scope are required')
    items=record['evidence']
    if type(items) is not dict or not all(named(k) and named(v) for k,v in items.items()):
        raise ValueError('Use evidence IDs mapped to nonempty strings')
    return items

def compare(expected,received):
    source=validate(expected)
    incoming=validate(received)
    boundary=[k for k in ('case','scope')if expected[k]!=received[k]]
    missing=sorted(source.keys()-incoming.keys())
    added=sorted(incoming.keys()-source.keys())
    changed=sorted(k for k in source.keys()&incoming.keys() if source[k]!=incoming[k])
    return dict(status='review' if boundary or missing or added or changed else 'equal',
                boundary=boundary,missing=missing,added=added,changed=changed)

def load(path):
    def distinct(pairs):
        obj={}
        for k,v in pairs:
            if k in obj:raise ValueError('Duplicate JSON key')
            obj[k]=v
        return obj
    return json.loads(Path(path).read_text(encoding='utf8'),object_pairs_hook=distinct)

def main(argv):
    if len(argv)!=3:
        print('Usage: python3 handoff_check.py expected.json received.json',file=sys.stderr)
        return 2
    try:out=compare(load(argv[1]),load(argv[2]))
    except (ValueError,OSError,RecursionError) as ex:
        print(str(ex),file=sys.stderr)
        return 2
    print(json.dumps(out,sort_keys=True))
    return int(out['status']!='equal')
if __name__=='__main__':sys.exit(main(sys.argv))
