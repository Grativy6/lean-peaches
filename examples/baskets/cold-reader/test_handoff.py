"""Exercise the stand-alone comparator on all three policies and explicit changes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sys,subprocess
from handoff_check import compare,load
import allocate,relay
HERE=Path(__file__).resolve().parent

def pair(m,r):
    base=allocate.get('cases.json')[m['block']]['batch']
    ticket=next(v for v in base if v['id']==r['id'][:-1])
    scope=ticket['scope'] if r['id'][-1]=='C' else relay.prior(ticket)
    data={i:p for i,s,p in relay.live(ticket,scope)}
    keep={i:data[i] for i in m['keep'][ticket['id']] if i in data}
    return tuple(dict(case=ticket['id'],scope=scope,evidence=x) for x in (data,keep))
def sample():
    f=next(m for m in allocate.get('results/pilot03.json').values() if m['block']=='B4' and m['mode']=='fixed')
    r=next(x for x in f['rows'] if x['id']=='VKUP')
    return pair(f,r)
def main():
    totals={}
    for m in allocate.get('results/pilot03.json').values():
        tally=totals.setdefault(m['mode'],[0,0])
        for r in m['rows']:
            x,y=pair(m,r)
            a=compare(x,y)
            diff=a['status']=='review'
            assert diff==(r['full']!=r['held'])
            assert not (a['changed'] or a['boundary'] or a['added'])
            if diff:
                assert a['missing']
                tally[0]+=1
                tally[1]+=int(r['full'][3]!=r['held'][3])
    print('PASS all 144 handoffs. Differences and changed actions',totals)
    x,y=sample()
    assert x==load(HERE/'examples/expected.json') and y==load(HERE/'examples/received.json')
    assert compare(x,y)['missing']==['R142']
    same_count=dict(x,evidence={'R142':'DIFFERENT','L786':'E455 E672'})
    tests=[(x,0,'equal'),(y,1,'missing'),(same_count,1,'changed'),
            (dict(y,evidence={'R999':'SAME','L786':'E455 E672'}),1,'added'),
            (dict(x,scope='v6/j55'),1,'boundary'),(dict(x,case='OTHER'),1,'boundary'),
            ('{"case":"A","case":"B"}',2,None),(dict(x,evidence={'':'unknown'}),2,None),
            ('{',2,None)]
    with TemporaryDirectory() as tmp:
        p=Path(tmp)/'incoming.json'
        for record,exit_code,field in tests:
            p.write_text(record if isinstance(record,str) else json.dumps(record))
            res=subprocess.run([sys.executable,'-B',str(HERE/'handoff_check.py'),str(HERE/'examples/expected.json'),str(p)],
                               capture_output=True,timeout=10)
            assert res.returncode==exit_code
            if field is None:
                assert not res.stdout
            else:
                z=json.loads(res.stdout)
                assert z['status']=='equal' if field=='equal' else z[field]
    print('PASS 9 CLI checks including replacement at unchanged count, wrong scope, invalid and duplicate keys.')
    assert compare(y,y)['status']=='equal' and y!=x
    print('LIMIT replacing both inputs with the same damaged copy still gives equal.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep assertions enabled')
    main()
