"""Read each legacy desk in isolation. Compare ordered request/answer rows, never just totals."""
from __future__ import annotations
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from itertools import product
import argparse, contextlib, io, json, os, subprocess, sys
from names import need, crosswalk

HERE=Path(__file__).resolve().parent
DESK=HERE.parent
sys.path.insert(0,str(DESK/'cold-reader'))
from handoff_check import compare, load
if not __debug__:raise RuntimeError('Keep assertions enabled.')
def sha(data):return sha256(data).hexdigest()
def dump(obj):return json.dumps(obj,separators=(',',':'),ensure_ascii=True,sort_keys=True)
def join(t):return ' '.join(map(str,t))

def inputs(b,c):
    # Rebuild all the old finite comparison domains from their original functions.
    if b==2:
        return list(zip(*c.suite(),strict=True))
    if b==3:
        tapes=set(c.histories(4))
        tapes.update((i,j,i) if i!=j else (i,i) for i,j in product(range(17),repeat=2))
        return [(join(t),join(c.predict(t)))for t in sorted(tapes)]
    if b==4:
        tapes=[t for n in range(1,10)for t in product(range(3),repeat=n)]
        tapes.extend([tuple(range(17))*3,tuple(reversed(range(17)))*3])
        tapes.extend((i,j,i,i,j,j)for i,j in product(range(17),repeat=2) if max(i,j)>=3)
        return [(join(t),join(c.oracle(t)))for t in tapes]
    if b==5:
        return [(join(t),c.observe(*t))for t in c.snapshots()]+[(s,'bad-input')for s in
                 ('','bad','-1 0 0 1','17 1 0','0 0 0 0 0')]
    if b==6:
        pairs=[t for n in range(8) for fmt in 'CL' for t in c.readouts(fmt,n,c.dictionary(fmt,n))]
        for fmt in 'CL':
            for i,val in product(range(17),range(3)):
                row=tuple(val if i==j else 2 for j in range(17))
                pairs.append((join([fmt,17,*c.marks(fmt,row)]),c.key(row)))
        return pairs+[(s,'hold')for s in
            ('C 18 0 0','L -1 0 0','C 1 2 0','C 0 0 1','X 2 1 2','L 1 0 4','C 1 2','C 0 0 0 0','')]
    if b==7:
        # A constructive witness can pick any legal third state. Retain Python's entire allowed set.
        pairs=[]
        for n in range(8):
            for (a,i),bad in c.verify_all(n).items():
                pairs.append((f'{a} {i}',frozenset(bad)))
        return pairs+[(s,None)for s in ('0 1','2 0','0000 0 x','01a 0','0 -1','0'*18+' 0','','1')]
    if b==8:
        c.validate()
        return [*c.audits(),*c.queries()]
    raise ValueError('This replay edition covers B02 to B08.')

def execute(exe,requests):
    payload=('\n'.join(requests)+'\n').encode('ascii')
    proc=subprocess.run([exe],input=payload,capture_output=True,check=True,timeout=100)
    lines=proc.stdout.decode('ascii').split('\n')
    need(lines[-1]=='' and len(lines)==len(requests)+1,'invalid framing')
    return lines[:-1]

def compile_reader(src,out,b,opt):
    def build(name,file,*extra):
        dest=out/name
        subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
            *extra,str(src/file),'-o',str(dest)],check=True,timeout=90)
        return dest
    aux=None
    if b==2:
        lib=build('liboffer.rlib','offer.rs','--crate-type=lib','--crate-name=offer')
        main=build('run','run.rs','--extern','offer='+str(lib))
    else:
        main=build('run',{3:'printer',7:'witness',8:'scope'}.get(b,'desk')+'.rs')
        if b==7:aux=build('decode','desk.rs')
    return main,aux

def normalized(b,claim):
    if b!=7:return claim
    return 'invalid' if claim is None else ('vulnerable' if claim else 'robust')

def wires(c,pairs,reply,decoder):
    images=[]
    output=[]
    for (query,allowed),r in zip(pairs,reply,strict=True):
        if r in ('invalid','robust'):
            output.append(r)
            continue
        a,i=query.split()
        i=int(i)
        after=a[:i]+str(int(a[i])+1)+a[i+1:]
        kind,n,f,t=r.split()
        f,t=int(f),int(t)
        (u,x),(v,y)=c.encoded(a),c.encoded(after)
        need(kind=='C' and int(n)==len(a) and f in (u,v) and t>=0 and (t^x)&(t^y)==0,query)
        images.append((r,allowed,query))
        output.append('vulnerable')
    need(len(images)==11191,'wrong witness count')
    reads=execute(decoder,[r for r,_,_ in images])
    for (image,allowed,query),state in zip(images,reads,strict=True):
        need(state in allowed and image==join(['C',len(state),*c.encoded(state)]),[query,image,state])
    return output,sha(''.join(dump([q,r,s])+'\n' for (r,_,q),s in zip(images,reads,strict=True)).encode())

def difference(a,b):
    for i,(x,y)in enumerate(zip(a,b),1):
        if x!=y:return i,x,y
    if len(a)!=len(b):return min(len(a),len(b))+1,len(a),len(b)
    return None

def transcript(queries,replies):
    return sha(''.join(dump(row)+'\n'for row in zip(queries,replies,strict=True)).encode('ascii'))

# Fixed cross-checks chosen before the new replay. Covers repeated and rejected input.
tests={
  2:(45260,'2 2 0 1 0','0 0 1','0 1 0'),
  3:(7637,'0 16 0',None,None),
  4:(29805,'0 0 0','01X 2 0 1','010 2 0 1'),
  5:(5052,'17 0 0 1','hold-lamp','consistent'),
  6:(87491,'C 1 0 0','0','hold'),
  7:(14224,'02 0','vulnerable','robust'),
  8:(20668,'read 1110020 DeskLaw 2','Palette.DeskLaw','Quota.DeskLaw'),
}
def inventory(t):
    p=DESK/t['folder']
    name=t['module']
    sources=[p/'check.py',p/'verify.py',*sorted((p/'rust').glob('*.rs'))]
    if t['b']==8:sources+=sorted((p/'common/census').glob('*'))
    primary=[p/'lean'/(name+'.lean'),p/'rocq'/(name+'.v'),p/'common'/(name+'.terms'),p/'index.html']
    need([sha(x.read_bytes())for x in primary]==t['files'],name+' differs from source edition')
    sources.extend(primary)
    return {x.relative_to(p).as_posix():sha(x.read_bytes())for x in sources}

def replay(b):
    need(b in tests,'select B02 through B08')
    row=crosswalk()[b-1]
    p=DESK/row['folder']
    sources=inventory(row)
    sys.path.insert(0,str(p))
    import check as c
    need(Path(c.__file__).resolve()==p/'check.py','wrong reader')
    with contextlib.redirect_stdout(io.StringIO()):
        pairs=inputs(b,c)
    queries,raw=zip(*pairs)
    expect=[normalized(b,x)for x in raw]
    count,probe,want,wrong=tests[b]
    need(len(queries)==count,'population')
    pos=queries.index(probe)
    if b==3:
        want='001 65536 011 1'
        wrong='010 65536 011 1'
    need(expect[pos]==want,(b,pos,expect[pos],want))
    reference=transcript(queries,expect)
    variants=[]
    with TemporaryDirectory() as tmp:
        for opt in (0,3):
            main,aux=compile_reader(p/'rust',Path(tmp),b,opt)
            for flip in (False,True):
                observed=execute(main,queries[::-1] if flip else queries)
                if flip:observed.reverse()
                witness=None
                if b==7:observed,witness=wires(c,pairs,observed,aux)
                diff=difference(expect,observed)
                need(diff is None, ('first difference',b,diff))
                got=transcript(queries,observed)
                need(got==reference,'digest mismatch')
                variants.append((got,witness))
                observed[pos]=wrong
                need(difference(expect,observed)==(pos+1,want,wrong),'negative control')
    need(len(set(variants))==1,'order altered accepted witness')
    need(inventory(row)==sources,'source changed during comparison')
    evidence={**sources,'request-answer':reference}
    if variants[0][1]:evidence['witness']=variants[0][1]
    seal={'case':f'B{b:02}','scope':row['module']+'/ordered-requests/v1','evidence':evidence}
    damaged={**seal,'evidence':{**evidence,'request-answer':transcript(queries,observed)}}
    need(compare(seal,damaged)['changed']==['request-answer'],'same-count substitution')
    need(compare(damaged,damaged)['status']=='equal','duplicated source')
    return dict(b=b,receipt=seal,count=len(queries),unique=len(set(queries)),digest=reference,
        rust_levels=[0,3],orders=['forward','reversed'],control=dict(index=pos+1,request=probe,answer=want,changed=wrong))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('basket',type=int,choices=sorted(tests))
    parser.add_argument('--record',action='store_true',help='emit JSON to stdout instead of comparing with the saved packet')
    args=parser.parse_args()
    data=replay(args.basket)
    if args.record:print(dump(data))
    else:
        saved=load(HERE/'cards'/f'B{args.basket:02}'/'record.json')
        status=compare(saved['receipt'],data['receipt'])
        need(status['status']=='equal' and saved==data,('differs from saved comparison',status))
        print('PASS',saved['receipt']['case'],data['count'],'rows',data['digest'])
        print('CONTROL',data['control'])
