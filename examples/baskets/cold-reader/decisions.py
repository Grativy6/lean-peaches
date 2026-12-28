"""Review frozen scope losses. Read-only except for ordinary stdout."""
from pathlib import Path
import json,sys
import allocate,generate,relay
HERE=Path(__file__).resolve().parent
def require(ok,msg):
    if not ok:raise ValueError(msg)
def get(n):return json.loads((HERE/n).read_bytes())
def calculate():
    r=allocate.measure(HERE/'budget/returns')
    require(r==get('results/pilot03.json'),'recorded returns')
    batches=get('cases.json')
    modes={}
    for mode in ['fixed','pool','flag']:
        out=[m for m in r.values() if m['mode']==mode]
        require({m['block'] for m in out}=={'B3','B4'} and len(out)==2,mode)
        for m in out:
            require(not m['unexpected'],'extra rows')
            require(m['used']<=36,'batch budget')
            for t in batches[m['block']]['batch']:
                retained=m['keep'][t['id']]
                require(set(need_now(t))<=set(retained),'dropped live evidence')
                require(len(retained)==len(set(retained)),'repeated item')
                if mode=='fixed':require(len(retained)<=3,'slot budget')
        rows=[t for m in out for t in m['rows']]
        require(len(rows)==48 and len({r['id']for r in rows})==48,'request accounting')
        met={k:sum(row[k]for row in rows) for k in ['exact','move','supported','accurate','unsafe','dispute_lost']}
        met.update(current=sum(t['exact'] for t in rows if t['id'].endswith('C')),
            previous=sum(t['exact'] for t in rows if t['id'].endswith('P')),
            used=sum(m['used'] for m in out),input_bytes=sum(m['bytes']for m in out),
            disputes=sum(t['full'][3]=='DISPUTE' for t in rows),
            missed=[t['id']for t in rows if not t['exact']])
        modes[mode]=met
    # Do not treat the host's choices as evidence that a reply is grounded.
    controls()
    return modes
def need_now(t):return [x[0] for x in relay.live(t,t['scope'])]
def controls():
    current=next(t for t in get('cases.json')['B4']['batch'] if t['id']=='VKU')
    old=dict(current,scope=relay.prior(current))
    complete=generate.oracle(old)
    require(complete[1:4]==['NO','TWO','DISPUTE'],'dispute')
    damaged=dict(old,items=[q for q in old['items'] if q[0]!='R142'])
    require(generate.oracle(damaged)[1:4]==['OPEN','TWO','REQUEST'],'missing hinge')
    shown=next(t for t in get('cases.json')['B1']['batch'] if t['kind']=='bad-split')
    ungrounded=dict(shown,items=[q for q in shown['items'] if q[0][0]!='L'])
    require(generate.oracle(ungrounded)[1:4]==['YES','UNKNOWN','REQUEST'],'unseen record')
    require(generate.oracle(shown)[1:4]==['YES','ONE','DISPUTE'],'split')
    # Two distinct underlying worlds with precisely the same filed data.
    a=ungrounded['items']+[['L000',shown['scope'],'E000 E000']]
    b=ungrounded['items']+[['L000',shown['scope'],'E000 E001']]
    require(a[:-1]==b[:-1] and generate.oracle(dict(shown,items=a))[2]!=generate.oracle(dict(shown,items=b))[2],'twins')
    require(generate.oracle(dict(shown,items=ungrounded['items']+
            [['D000',shown['scope'],'extra display']]))==generate.oracle(ungrounded),'display copy')
def field(s):
    r=get('results/pilot03.json')
    matched=0
    for part in r.values():
        for row in part['rows']:
            if row['id'] not in (s,s+'C',s+'P'):continue
            matched+=1
            print(part['mode'],row['id'],'full',*row['full'][1:],'retained',*row['held'][1:],'returned',*(row['returned'] or ['malformed']))
    require(matched>0,'Choose a ticket such as VKU or AXG.')
def summary():
    for k,v in calculate().items():print(k,json.dumps(v,sort_keys=True))
    print('PASS all 144 returned decisions recomputed, 36 positions per batch, dropped comparison, paired worlds and repeated displays.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep assertions enabled')
    summary()
    if len(sys.argv)>1:field(sys.argv[1].upper())
