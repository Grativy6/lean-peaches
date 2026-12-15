"""Export a small CLEAN board. One state per possible second stop.
The first visit is free, so use its cheapest approach to that stop.
The state space describes starting rows only. Keep future menus separate.
"""
import argparse
import json
from hashlib import sha256
from pathlib import Path

CASES=('original','move40','move41','both','outside','three')


def scenario(case):
    if case=='three':
        return [10,110,210],{x:x for x in (15,18,113,120,211,226)},[211,18,120,226]
    if case=='outside':
        return [4,7],{x:x for x in (1,5,9)},[5,9]
    shifts={'original':(), 'move40':(40,), 'move41':(41,), 'both':(40,41)}
    q={x:x+1463*int(x in shifts[case]) for x in [13,40,41,52,90]}
    kept=[13,90]+([] if case=='both' else [41 if case=='move40' else 40])
    return [10,94],q,kept


def visits(case,switches):
    green,quiet,_=scenario(case)
    return [green if j%2==0 else list(quiet.values()) for j in range(switches)]


def packet(case,which='all',drop=None):
    greens,places,kept=scenario(case)
    if which=='pair':
        if case=='three':
            raise ValueError('Use saved for the four parity witnesses or all for the full list.')
        kept=kept[:2]
    elif which=='all':
        kept=list(places)
    elif which!='saved':
        raise ValueError('Unknown selection.')
    if drop is not None and drop not in kept:
        raise ValueError('The named starting row is absent.')
    states=[]
    for name in kept:
        if name==drop:
            continue
        q=places[name]
        val=('even' if q%2==0 else 'odd') if case=='three' else str(name)
        states.append(dict(id='q'+str(name),reading='Green then Quiet in '+case,
                           answers=dict(value=val,stop=str(q),paid=str(min(abs(g-q) for g in greens)))))
    subjects=dict(value='Was visit two even?' if case=='three' else 'Which Quiet label at visit two?',
                  stop='Actual endpoint on the line',paid='Cheapest initial move')
    return dict(questions=list(subjects),subjects=subjects,states=states)


def shelf():
    raw=Path(__file__).with_name('questions.json').read_bytes()
    chapter=json.loads(raw)
    entries=chapter.pop('entries')
    if len(entries)!=len({row['key']for row in entries}) or len(entries)!=8:
        raise ValueError('Expected eight distinct entries.')
    print(json.dumps([dict(profile='clean-peaches.lookup/1',index='questions.json',
                           index_sha256='sha256:'+sha256(raw).hexdigest(),
                           chapter=chapter,entry=e) for e in entries],indent=2))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--case',choices=CASES,default='original')
    ap.add_argument('--keep',choices=['all','saved','pair'],default='all')
    ap.add_argument('--drop',type=int)
    ap.add_argument('--shelf',action='store_true')
    args=ap.parse_args()
    if args.shelf:
        shelf()
    else:
        try:
            print(json.dumps(packet(args.case,args.keep,args.drop)))
        except ValueError as exc:
            ap.error(str(exc))
