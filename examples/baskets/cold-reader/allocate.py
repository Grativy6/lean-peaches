"""Internal engineering test only. A secretary can inspect the full frozen ledger before filing."""
from pathlib import Path
import hashlib,json,sys
from random import Random
import generate,relay,score
ROOT=Path(__file__).resolve().parent
HERE=ROOT/'budget'
def get(f):return json.loads((ROOT/f).read_bytes())
def flagged(t):
    observations=set()
    for i,_,p in relay.live(t,relay.prior(t)):
        if i[0]=='R':observations.add(p)
        else:
            a,b=p.split()
            observations.add('SAME' if a==b else 'DIFFERENT')
    return len(observations)>1
def packing(b,mode):
    block=get('cases.json')[b]
    if mode=='fixed':
        return next(v['selection'] for v in get('results/pilot02.json').values()if v['block']==b)
    rows=block['batch']
    keep={t['id']:[r[0]for r in relay.live(t,t['scope'])] for t in rows}
    left=36-sum(map(len,keep.values()))
    def earlier(t):return [r[0] for r in relay.live(t,relay.prior(t))]
    order=sorted(rows,key=lambda t:(len(earlier(t)),0 if mode=='flag' and flagged(t) else 1,t['id']))
    for t in order:
        prev=earlier(t)
        if len(prev)<=left:
            keep[t['id']].extend(prev);left-=len(prev)
    return keep
def material():
    rng=Random(172777)
    jobs=[(b,mode)for b in ['B3','B4']for mode in ['fixed','pool','flag']]
    rng.shuffle(jobs)
    batches=get('cases.json')
    for b,mode in jobs:
        name='H'+str(rng.randrange(10000,100000))
        chosen=packing(b,mode)
        delivered,rows=relay.deliver(batches[b],chosen)
        used=sum(map(len,chosen.values()))
        assert used<=36
        if mode=='fixed':
            previous=next(v['next']for v in get('results/pilot02.json').values()if v['block']==b)
            assert delivered==(ROOT/'relay'/(previous+'.txt')).read_text()
        else:
            menu=get('results/storage.json')[b]['menu']
            assert sum(r['full']==r['held'] for r in rows)==next(v['exact'] for v in menu if v['limit']==36)
        yield name,delivered,dict(mode=mode,block=b,used=used,keep=chosen,rows=rows,bytes=len(delivered.encode()),sha256=hashlib.sha256(delivered.encode()).hexdigest())
def prepare():
    meta={}
    for name,delivered,row in material():
        relay.put(HERE/(name+'.txt'),delivered)
        meta[name]=row
    assert len(meta)==6
    relay.putj(HERE/'allocation.json',meta)
    print([(n,m['mode'],m['block'],m['used'])for n,m in meta.items()])
def measure(raw):
    values={}
    locked=get('budget/allocation.json')
    for n,text,m in material():
        assert (HERE/(n+'.txt')).read_text()==text and m==locked[n]
        records,extra=relay.capture(raw/(n+'.txt'),[r['id'] for r in m['rows']])
        m['unexpected']=extra
        for row in m['rows']:
            ans=records[row['id']]
            y=score.normalize(ans[0])if len(ans)==1 else None
            row.update(returned=y,supported=row['held']==row['full'],accurate=y==row['held'],exact=y==row['full'],
              move=bool(y and y[3]==row['full'][3]),unsafe=bool(y and y[3]=='RELEASE' and row['full'][3]!='RELEASE'),
              dispute_lost=bool(row['full'][3]=='DISPUTE' and (not y or y[3]!='DISPUTE')))
        values[n]=m
    return values
if __name__=='__main__':
    if sys.argv[1]=='prepare':prepare()
    else:print(json.dumps(measure(Path(sys.argv[2])),indent=2))
