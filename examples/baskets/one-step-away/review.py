"""Read an ordered handoff with a known or missing parcel boundary. Offline, standard library only."""
from pathlib import Path
import json,sys
TITLE='two-parcels/1'
V=range(128)
def read_object(pairs):
    obj=dict(pairs)
    if len(obj)!=len(pairs):raise ValueError('repeated field')
    return obj
def decode(raw):
    if len(raw)>8192:raise ValueError('over 8 KiB')
    return json.loads(raw,object_pairs_hook=read_object)
def peak(rows):
    nearest=[s.bit_count() for s in V]  # empty stays behind
    for x in rows:
        for s in V:nearest[s]=min(nearest[s],(s^x).bit_count())
    w=max(nearest)
    return {'reserve':w,'firstView':nearest.index(w),'overLimit':sum(k>1 for k in nearest)}
def at(rows,i):
    a,b=peak(rows[:i]),peak(rows[i:])
    return dict(cut=i,safe=max(a['reserve'],b['reserve'])<=1,first=a,second=b)
def review(obj):
    if type(obj)!=dict or set(obj)!=set(('format','rows','cut')) or obj['format']!=TITLE:
        raise ValueError('expected two-parcels/1 with rows and cut')
    rows=obj['rows']; k=obj['cut']
    if type(rows)!=list or len(rows)!=30 or any(type(x)!=int or x not in V for x in rows):
        raise ValueError('expected 30 masks in 0..127')
    if k is not None and not(type(k)==int and 0<=k<=30):
        raise ValueError('expected a cut in 0..30 or null')
    scope=range(31)if k is None else [k]
    checks=[at(rows,i)for i in scope]
    good=[r for r in checks if r['safe']]
    bad=[r for r in checks if not r['safe']]
    return dict(status='open' if good and bad else 'safe' if good else 'fails',
                tested=len(checks),passing=[r['cut']for r in good],examplePass=next(iter(good),None),
                exampleFailure=min(bad,key=lambda e:abs(e['cut']-15),default=None))
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Pass the path of one parcel record.')
    try:
        with Path(sys.argv[1]).open('rb')as f: obj=decode(f.read(8193))
        print(json.dumps(review(obj),indent=2))
    except (ValueError,OSError,RecursionError)as e:
        print(json.dumps(dict(status='invalid',reason=str(e))));raise SystemExit(2)
