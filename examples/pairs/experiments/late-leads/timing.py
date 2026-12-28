"""Check whether complete traces can share one deterministic controller.

A run contains a display name, the initially visible value, an ordered
list of (sent batch, received value) pairs, and a terminal result.
All fields are JSON data. Only complete earlier pairs are visible when
the current action is selected. Use python3 -B timing.py for a demo.
"""
import json
import sys


def encode(value):
    return json.dumps(value, allow_nan=False, sort_keys=True, separators=(',', ':'))


def audit(traces):
    """Return the first pair needing incompatible actions, or a count.

    Each policy key contains only "known" and the completed transcript.
    "name" stays outside the key. Equality is canonical JSON in this
    representation. An array is ordered, even inside a request.
    """
    choices = {}
    runs = 0
    for record in traces:
        if set(record) != {'name', 'known', 'steps', 'result'}:
            raise ValueError('Expected name, known, steps and result')
        name, steps = record['name'], record['steps']
        if not isinstance(name, str) or not isinstance(steps, list):
            raise ValueError('Use a string name and an array of steps')
        runs += 1
        past = []
        for index in range(len(steps) + 1):
            if index == len(steps):
                action = ['stop', record['result']]
            else:
                step = steps[index]
                if not isinstance(step, list) or len(step) != 2:
                    raise ValueError('A step must contain a request and a reply')
                action = ['send', step[0]]
            key = encode([record['known'], past])
            value = encode(action)
            previous, expected = choices.setdefault(key, (name, value))
            if expected != value:
                known, history = json.loads(key)
                return dict(ok=False, step=index, known=known, history=history,
                            first=[previous, json.loads(expected)],
                            second=[name, json.loads(value)])
            if index < len(steps):
                past.append(step)
    return dict(ok=True, runs=runs, decisions=len(choices))


def sample(early=False, peek=False):
    # A mock scanner gets a side indication and a zero reading together.
    # The reference stripe is present on the indicated side only.
    for side in ('left', 'right'):
        known = {'job': 'read reference'}
        if early:
            known['side'] = side
        request = ['zero', side] if peek or early else ['zero']
        reply = {'zero': 0, 'side': side}
        if len(request) == 2:
            reply['stripe'] = 1
        steps = [[request, reply]]
        if len(request) == 1:
            steps.append([[side], {'stripe': 1}])
        yield dict(name='fixture ' + side, known=known, steps=steps, result=1)


def main():
    if len(sys.argv) == 1:
        for label, rows in [('wait', sample()), ('peek', sample(peek=True)),
                            ('known early', sample(early=True))]:
            print(label, encode(audit(rows)))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit('Use timing.py [complete-runs.json]')
    with open(sys.argv[1], encoding='utf-8') as source:
        records = json.load(source)
    if not isinstance(records, list) or not records:
        raise SystemExit('Supply a nonempty JSON array of complete runs')
    verdict = audit(records)
    print(encode(verdict))
    return 0 if verdict['ok'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
