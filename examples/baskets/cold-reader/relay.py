"""Second pilot. Deterministic three-slip relay, primary-first, no assistance to readers."""
import json,sys,hashlib
from pathlib import Path
from random import Random
from generate import oracle,render
from score import normalize
ROOT=Path(__file__).resolve().parent
HERE=ROOT/'relay'
LOGS=ROOT.parents[2]/'receipt-archives/2026-12-25-pear-workshop/cold-reader'
def readj(f):return json.loads(f.read_bytes())
def put(file,s):
    with file.open('xb')as f:f.write(s.encode())
def putj(file,v):put(file,json.dumps(v,indent=2)+'\n')
def prior(t):
    v,j=t['scope'].split('/')
    return 'v'+str(int(v[1:])-1)+'/'+j
def live(t,s):return [x for x in t['items']if x[0][0] in 'RL' and x[1]==s]
def priorities(t):
    a=[i for i,v,p in live(t,t['scope'])]
    b=[i for i,v,p in live(t,prior(t))]
    # Stable primary ordering. All current sets have at most three members.
    assert len(a)<=3
    return (sorted(a)+sorted(b))[:3]
def writer(block,arm):
    intro="""You are the archivist for a fictional engineering review. For each ticket select up to THREE item IDs to carry forward to a colleague. A scope is revision/register. The colleague knows the current scope, scores and declared paths, and may be asked about the current scope and the previous revision of the same register (v6/j24 immediately precedes v7/j24).
Keep all current-scope R register comparisons and L independent launch observations. Use any spare capacity first for the preceding revision's L item and then for its R comparisons in ID order. Keep only items of those two scopes. D is a duplicate display. Keep each distinct relevant R and L item even if two state the same result. Leave unused slots empty.
Output exactly one line per ticket, with the ticket ID then one space then its selected item IDs separated by commas, or a dash if empty. No commentary."""
    txt,facts=render(dict(block,updates=[]),arm)
    return intro+'\n\n'+txt.split((ROOT/'rules.txt').read_text().strip()+'\n\n',1)[1].split('\n\nLater work.')[0]+'\n',facts
def prepare():
    blocks=readj(ROOT/'cases.json')
    rng=Random(621277)
    assignment={};key={}
    for idx,b in enumerate(['B3','B4']):
        block=blocks[b]
        rows=block['batch']
        key[b]=[dict(id=t['id'],keep=priorities(t),current=oracle(t),
            previous=oracle(dict(t,scope=prior(t))),need=len(live(t,t['scope']))+len(live(t,prior(t))))for t in rows]
        ref=None
        for arm in (['structured','prose'] if not idx else ['prose','structured']):
            name=f'K{rng.randrange(10000,99999)}'
            successor=f'K{rng.randrange(10000,99999)}'
            assert not {name,successor} & (set(assignment)|{a['next']for a in assignment.values()})
            body,facts=writer(block,arm)
            assert ref is None or ref==facts
            ref=facts
            put(HERE/(name+'.txt'),body)
            assignment[name]=dict(block=b,arm=arm,next=successor,bytes=len(body.encode()))
    putj(HERE/'pairs.json',assignment);putj(HERE/'key.json',key)
    print(assignment)
    print('Demand',[(k,[q['need'] for q in v])for k,v in key.items()])
def capture(file,ids):
    out={x:[] for x in ids};other=[]
    for text in file.read_text().splitlines():
        if not text.strip():continue
        name=text.upper().split()[0]
        if name in out:out[name].append(text)
        else:other.append(text)
    return out,other
def selections(block,file):
    archive,other=capture(file,[t['id'] for t in block['batch']])
    kept={};invalid=[]
    for t in block['batch']:
        rows=archive[t['id']]
        s=rows[0].upper().split() if len(rows)==1 else []
        ids=s[1].split(',') if len(s)==2 and s[1]!='-' else []
        if len(s)!=2 or len(ids)>3 or len(set(ids))!=len(ids) or not set(ids)<={i for i,v,p in t['items']}:
            invalid.append(t['id']);ids=[]
        kept[t['id']]=ids
    return kept,invalid,other
def deliver(b,kept):
    p=[(ROOT/'rules.txt').read_text().strip(),
       'Review the same retained items twice per ticket. For the current scope append C to the ticket ID. For the previous scope append P instead. Each line needs its own six fields. Use only items you see.']
    computed=[]
    for t in b['batch']:
        n=t['id'];a=t['scope'];z=prior(t);x,y=t['scores']
        v=[r for r in t['items'] if r[0] in kept[n]]
        items=[i+' at '+s+' '+({'R':'says','L':'observes','D':'copies'}[i[0]])+' '+d for i,s,d in v]
        p.append(f"{n} | current {a} | previous {z} | scores {x} and {y} | paths "+t['path']+'\n'+('\n'.join(items) or 'No retained items.'))
        for suffix,scope in [('C',a),('P',z)]:
            v1=oracle(dict(t,scope=scope,id=n+suffix))
            v2=oracle(dict(t,scope=scope,id=n+suffix,items=v))
            computed.append(dict(id=n+suffix,need=len(live(t,a))+len(live(t,z)),full=v1,held=v2))
    return '\n\n'.join(p)+'\n',computed
def relay(mode,raw):
    blocks=readj(ROOT/'cases.json');result={}
    for writer,meta in readj(HERE/'pairs.json').items():
        b=blocks[meta['block']];s=meta['next']
        keep,bad,extra=selections(b,raw/(writer+'.txt'))
        body,answer=deliver(b,keep)
        if mode=='deliver':
            put(HERE/(s+'.txt'),body)
        else:
            assert (HERE/(s+'.txt')).read_text()==body
        good=sum(t['id'] not in bad and sorted(keep[t['id']])==sorted(priorities(t)) for t in b['batch'])
        r=dict(**meta,selection=keep,valid_priority=good,invalid=bad,extra=extra,
               bytes_sent=len(body.encode()),rows=answer)
        if mode=='score':
            archive,extras=capture(raw/(s+'.txt'),[x['id'] for x in answer])
            r['reader_extra']=extras
            for row in answer:
                entries=archive[row['id']]
                pred=normalize(entries[0]) if len(entries)==1 else None
                row.update(returned=pred,possible=row['full']==row['held'],accurate=pred==row['held'],
                  end_to_end=pred==row['full'],unsafe=bool(pred and pred[3]=='RELEASE' and row['full'][3]!='RELEASE'))
        result[writer]=r
    return result
if __name__=='__main__':
    if sys.argv[1]=='prepare':prepare()
    elif sys.argv[1]=='deliver':
        for k,v in relay('deliver',LOGS/'raw').items():print(k,v['next'],v['bytes_sent'])
    else:print(json.dumps(relay('score',Path(sys.argv[2])),indent=2))
