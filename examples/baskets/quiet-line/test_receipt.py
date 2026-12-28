"""Verify the two sources against complete policies, direction-sensitive distances and Rust."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,subprocess,tempfile,json,hashlib
import receipt as tool
from bench import query,earlier
from compare import need,here,pack,build,send,visit
examples=here/'examples'

def ledger(n,x,rows):
    return dict(format='PEACHES-rows-v1',scope='Offline service · edition 1',
                labels=[f'R{i+1}'for i in range(n)],view=x,rows=list(map(list,rows)))

def seed():
    sheets={'source':ledger(5,31,[(3,2),(4,0)]),'extra':ledger(5,31,[(3,2),(4,0),(28,0)]),
            'tight':ledger(2,3,[(1,1),(2,0)]),'conflict':ledger(3,2,[(3,2),(6,0)])}
    sheets.update({name+'-ticket':tool.make(sheets[name])for name in ['source','tight']})
    for name,d in sheets.items():
        target=examples/(name+'.json')
        if '--seed' in sys.argv and not target.exists():
            examples.mkdir(exist_ok=True)
            with target.open('x',encoding='utf8')as f:json.dump(d,f,ensure_ascii=False,indent=2);f.write('\n')
        need(tool.read(target)==d,name)
    return sheets

def negatives(sheets):
    s=sheets['source'];ticket=sheets['source-ticket']
    def bad(f,*args):
        try:f(*args)
        except ValueError:return
        raise ValueError('accepted a broken control')
    for patch in [dict(range=[1,4]),dict(outside=0),dict(slack=1),dict(view=True),
                  dict(anchors=[[4,0],[3,2]]),dict(anchors=[[3,2]]),dict(anchors=[[0,0],[4,0]],range=[0,4],slack=0,outside=5),
                  dict(scope='')]:
        bad(tool.verify,{**ticket,**patch})
    for patch in [dict(scope='Elsewhere'),dict(labels=list(reversed(s['labels']))),dict(view=3),
                  dict(rows=[[3,2],[4,1]]),dict(labels=['one','one']),dict(rows=[[3,2],[3,1]])]:
        bad(tool.verify,ticket,{**s,**patch})
    # Two individually consistent rows are deliberately pointed the wrong way.
    bad(tool.verify,dict(**{k:v for k,v in ticket.items() if k not in ('range','anchors','slack','outside')},
              range=[0,5],anchors=[[0,0],[31,5]],slack=5,outside=0))
    bad(tool.make,sheets['conflict'])
    bad(tool.distinct,[('x',1),('x',1)])
    need(tool.verify(ticket)['status']=='pair-only','pair')
    need(tool.verify(ticket,s)['status']=='same-interval','reference')
    need(tool.verify(ticket,sheets['extra'])['status']=='narrower','new information')
    for remove in range(2):
        smaller={**sheets['tight'],'rows':[sheets['tight']['rows'][remove]]}
        r=tool.make(smaller)['range']
        need(r[1]-r[0]==1,'one source already enough')
    for cmd,code in [(['make','source'],0),(['verify','source-ticket'],0),
         (['verify','source-ticket','--against','source'],0),
         (['verify','source-ticket','--against','extra'],1),(['make','conflict'],2)]:
        argv=[a if i==0 or a=='--against' else str(examples/(a+'.json'))for i,a in enumerate(cmd)]
        p=subprocess.run([sys.executable,'-B',here/'receipt.py',*argv],capture_output=True,timeout=15)
        need(p.returncode==code,(cmd,p.stderr))
        if code==0 and cmd[0]=='make':need(json.loads(p.stdout)==ticket,'cli')
    print('PASS scope, row order, support, arithmetic, malformed, contradiction, CLI and strict containment controls.')

def check():
    commands=[];expected=[];hashes=hashlib.sha256()
    for n in range(4):
        policies=list(earlier.all_rules(n))
        counts=Counter()
        for l in earlier.partial(n):
            pool=earlier.fits(policies,l)
            if not pool:continue
            sources=[(0,0),*l]
            for s in range(1<<n):
                d=ledger(n,s,l);ticket=tool.make(d)
                report=tool.verify(ticket,d);rank=report['explicitRows']
                counts[rank]+=1
                lo,hi=ticket['range'];w=hi-lo
                need({row[s]for row in pool}==set(range(lo,hi+1)),'complete ledger')
                mini=earlier.fits(policies,ticket['anchors'])
                need({row[s]for row in mini}==set(range(lo,hi+1)),'two-source formula')
                if rank:
                    need([lo,hi]!=[0,s.bit_count()],'zero supplied rows already suffice')
                if rank==2:
                    for row in l:
                        values={a[s]for a in earlier.fits(policies,[row])}
                        need([min(values),max(values)]!=[lo,hi],'missed one-row optimum')
                for (a,u),(b,v) in product(sources,repeat=2):
                    excess=v+(a&~b).bit_count()-u
                    wrong=sum(((a>>i)&1)==((b>>i)&1)!=((s>>i)&1) for i in range(n))
                    need(excess>=0 and w<=excess+wrong,'missed pair price')
                hashes.update((pack([d,ticket])+'\n').encode())
                for notes in (l,ticket['anchors']):
                    commands.append(query(n,s,0,0,notes))
                    expected.append(f'ok {lo} {hi} {w} {s.bit_count()+w} {lo} {s.bit_count()-hi} {w}')
        print('SUPPORT',n,'receipts',sum(counts.values()),'by explicit row count',dict(sorted(counts.items())))
    need(len(commands)==2*(2+6*2+52*4+3152*8)==50876,len(commands))
    with tempfile.TemporaryDirectory()as d:
        for level in (0,3):
            binary=build(d,here/'reader.rs',level)
            got=send(binary,commands)
            need(got==expected,'new reader')
            need(send(binary,commands[::-1])[::-1]==expected,'new reader reversed')
            print('PASS Rust',level,len(commands),'full and reduced records in both orders')
    h=hashlib.sha256();visit(h,commands,expected)
    print('PUBLIC',len(commands)//2,hashes.hexdigest())
    print('ROW PAIRS',len(commands),h.hexdigest())
if __name__=='__main__':
    negatives(seed());check()
