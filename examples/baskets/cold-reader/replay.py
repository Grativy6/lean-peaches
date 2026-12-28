"""Replay the two pilots locally. No model invocation and no network."""
from pathlib import Path
from hashlib import sha256
from itertools import product
from collections import Counter
from tempfile import TemporaryDirectory
import subprocess, sys, os, json
import generate, score, relay

HERE=Path(__file__).resolve().parent
RAW=HERE/'returns'
def check(p,why):
    if not p:raise ValueError(why)
def get(f):return json.loads((HERE/f).read_bytes())
def digest(b):return sha256(b).hexdigest()

def reproduce():
    score.control()
    blocks,packs=generate.generate()
    check(get('cases.json')==blocks,'case construction')
    for name,d in packs.items():
        check((HERE/'packets'/(name+'.txt')).read_bytes()==d.pop('body').encode(),name)
    check(get('assignment.json')==packs,'packet control')
    for g,b in blocks.items():
        check(get('key.json')[g]==[dict(row=generate.oracle(t),condition=t['kind']) for t in generate.decisions(b)],g)
    first=score.report(RAW)
    check(first==get('results/pilot01.json'), 'recorded scores 01')
    check(len(first['pairs'])==4 and not first['missing'],'paired readers')
    for name,meta in get('relay/pairs.json').items():
        text,_=relay.writer(blocks[meta['block']],meta['arm'])
        check((HERE/'relay'/(name+'.txt')).read_text()==text,'archivist packet')
    second=relay.relay('score',RAW)
    check(second==get('results/pilot02.json'),'recorded scores 02')
    expected=set(first['readers'])|set(second)|{x['next']for x in second.values()}
    check({p.stem for p in RAW.glob('*.txt')}==expected,'reader coverage')
    for mode,v in first['arms'].items():
        print('01',mode,v['exact'],'/',v['n'],'unsafe',v['unsafe'],'actual-unsupported',v['unsupported'])
    for arm in ['prose','structured']:
        packets=[v for v in second.values() if v['arm']==arm]
        rows=[r for p in packets for r in p['rows']]
        print('02',arm,'selections',sum(p['valid_priority'] for p in packets),'/ 24',
              'as received',sum(r['accurate'] for r in rows),'/ 48',
              'end to end',sum(r['end_to_end'] for r in rows),'/ 48',
              'moves changed',sum(r['full'][3]!=r['held'][3] for r in rows),
              'unsafe',sum(r['unsafe'] for r in rows))
    check(all((v['selection']==q['selection']) for v in second.values() for q in second.values()
              if v['block']==q['block']),'matched selections')
    return blocks,second

def experiments(blocks,second):
    for b,block in blocks.items():
        for t in generate.decisions(block):
            yield b,t
    for writer,r in second.items():
        if r['arm']!='prose':continue
        b=r['block']
        for t in blocks[b]['batch']:
            for suffix,scope in [('C',t['scope']),('P',relay.prior(t))]:
                row=dict(t,id=t['id']+suffix,scope=scope)
                use=r['selection'][t['id']]
                yield b+'-full',row
                yield b+'-held',dict(row,items=[v for v in t['items'] if v[0] in use])
    # 24 filing inputs x 3 independent observations x four repeated/stale item patterns
    for i,(equal,path,relation,obs,noise) in enumerate(product([False,True],
             ['incomplete','shared','separate'],range(4),range(3),range(4))):
        rows=[]
        if relation&1:rows.append(['R100','v1/j1','DIFFERENT'])
        if relation&2:rows.append(['R101','v1/j1','SAME'])
        if obs:rows.append(['L102','v1/j1','A A' if obs==1 else 'A B'])
        if noise:rows.extend([['R103','v0/j1','SAME'],['L104','v1/j2','B B']])
        if noise>=2:rows.extend([['R105','v1/j2','DIFFERENT'],['L106','v0/j1','E F']])
        if noise==3:
            if relation:rows.append(['R107','v1/j1',rows[0][2]])
            rows.extend([['D108','v1/j2','R105'],['D109','v1/j2','R105']])
        yield 'grid',dict(id=f'T{i:03d}',scope='v1/j1',scores=['98','98' if equal else '95'],path=path,items=rows)
def stream(blocks,second):
    encoded=[];results=[]
    counts=Counter()
    for tag,t in experiments(blocks,second):
        encoded.append('\t'.join([tag,t['id'],t['scope'],*t['scores'],t['path']]+['@'.join(x) for x in t['items']]))
        results.append(' '.join([tag,*generate.oracle(t)]))
        counts[tag]+=1
    check(len(results)==448 and counts['grid']==288,'comparison domain')
    def end(a):return ('\n'.join(a)+'\n').encode()
    return end(encoded),end(results)

def rust(inp,expected):
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/('review.exe' if os.name=='nt' else 'review')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                            '-C',f'opt-level={opt}',str(HERE/'reader/receipt.rs'),'-o',str(path)],timeout=150,check=True)
            def run(s):return subprocess.run([path],input=s,capture_output=True,timeout=15)
            got=run(inp)
            check(got.returncode==0 and not got.stderr and got.stdout==expected,'full output')
            rev=run(b'\n'.join(reversed(inp.splitlines()))+b'\n')
            check(rev.returncode==0 and rev.stdout.splitlines()==list(reversed(expected.splitlines())),'reverse')
            h=b'B0\tCHK\tv1/j1\t98\t98\tseparate'
            for x in (b'B0',h+b'\tR111@v1/j1@OTHER',h+b'\tL200@v1/j1@a',h+b'\tL100@v1/j1@x x\tL200@v1/j1@a b',
                      h+b'\tR100@v1/j1@SAME\tR100@v1/j1@SAME',h.replace(b'separate',b'maybe')):
                bad=run(x+b'\n')
                check(bad.returncode==2 and not bad.stdout,'malformed')
            # Changing just the officially accepted comparison changes FILE.
            # The fixed independent log refuses to move along with it.
            case=h+b'\tL100@v1/j1@a b\tR101@v1/j1@DIFFERENT\n'
            check(run(case).stdout==b'B0 CHK YES TWO RELEASE R101 L100\n','positive')
            check(run(case.replace(b'DIFFERENT',b'SAME')).stdout==b'B0 CHK NO TWO DISPUTE R101 L100\n','mutant')
            print('PASS Rust',opt,'forward and reverse, six malformed rows and one false merge')
    print('PASS Python / Rust on 448 decision records',digest(expected))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep checks enabled')
    blocks,data=reproduce()
    inp,out=stream(blocks,data)
    rust(inp,out)
    check(out==(HERE/'results/decisions.txt').read_bytes(),'saved decision rows')
