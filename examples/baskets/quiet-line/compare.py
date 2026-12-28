"""Rebuild an ordered Crab Apples comparison from the original desk. One basket per process."""
import sys,hashlib,json,subprocess,os,io,contextlib,importlib.util
from pathlib import Path
from itertools import product,combinations
from tempfile import TemporaryDirectory
if not __debug__:raise SystemExit('Keep Python assertions enabled')
here=Path(__file__).resolve().parent
desk=here.parent
dirs=dict(enumerate('offline-desks one-extra before-going-offline moving-the-grant missing-row one-receipt-two-desks color-the-receipts which-rows below-the-roof one-row-away'.split(),14))
sources=dict(enumerate('branches range catalog transition table desks colors select roof fingerprint'.split(),14))
def need(ok,x):
    if not ok:raise ValueError(x)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pack(data):return json.dumps(data,ensure_ascii=True,separators=(',',':'),sort_keys=True)
def join(xs):return ' '.join(map(str,xs))
def invalid(ss):return [(s,'invalid')for s in ss]
def isolate(p):
    spec=importlib.util.spec_from_file_location('desk_'+p.parent.name.replace('-','_'),p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def build(d,source,level):
    exe=Path(d)/(source.stem+str(level)+('.exe'if os.name=='nt'else''))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={level}',source,'-o',exe],check=True,timeout=90)
    return exe
def send(exe,requests):
    data=('\n'.join(requests)+'\n').encode()if requests else b''
    r=subprocess.run([exe],input=data,capture_output=True,check=True,timeout=210)
    need(not r.stderr,r.stderr[:240])
    lines=r.stdout.decode('utf8').split('\n')
    need(lines.pop()=='','truncated last line')
    if requests:need(len(lines)==len(requests),'line count')
    return lines
def common(b):
    if b==17:return (16,'catalog.rs')
    if b==20:return (19,'desks.rs')
    if b in [22,23]:return (21,'select.rs')
    return None
def cases(b,c):
    if b==14:
        for p,r in product(range(13),range(18)):
            pos=c.inspect(p,r)
            yield from c.issue(p,r,pos)
            if p<=5 and r<=9:yield from c.scan(p,r,pos)
        for d in range(4):yield f'restart 4 9 {d}',f'lost-counter {d} {d}'
        yield from invalid(['merge 4 9 10 0 0 0','merge 4 9 1','merge 65 1','issue 0 0 0 0','issue 4 9 4 1','issue 4 9 1 0','issue 4 9 2 10','restart 1 0 0',''])
    if b==15:
        for p,r in product(range(3,7),range(2,11)):
            for q in range(p*(r//2-1)+1):
                yield join((p,r,q)),join(c.slots(p,r,q))
        yield from invalid(['2 9 0','4 9 13','3 1 0','3 7 0 1','4 10 -1','6 11 1',''])
    if b==16:
        yield from c.grid(product(range(1,7),range(13)))
        yield from c.desk()
        yield from invalid([f'plan 4 9 {k}'for k in range(221,256)])
        yield from invalid(['plan 0 0 0','demand 4 9 9 0 1 0','index 2 9 3 5','index 3 3 0 1','serve 2 3 4 2 3','plan 4 9 -1','plan 7 3 2',''])
    if b==17:
        for x,y in product(c.cases(),repeat=2):yield join(x+y),c.reference(x,y)
        yield from invalid(['','1 2 3 4 4 3 2 1','0 9 0 0 9 0 0','0 9 0 0 9 0 0 0 1','10 0 0 0 9 0 0 0','0 0 0 9 0 9 -2 2'])
    if b==18:
        rows=[]
        for n in range(4):
            q,values=c.sample(n,c.partial(n))
            rows.extend(zip(q,values,strict=True))
        q,values=c.sample(3,[((3,2),(3,2)),((3,2),(3,1)),((1,2),),((6,0),(3,2))])
        rows.extend(zip(q,values,strict=True))
        for q,(_,_,v)in rows:
            yield q,join(('forced' if len(v)==1 else 'open',min(v),max(v)))if v else 'inconsistent'
        yield from invalid(['','18 0','3 8','3 1 8=0','3 2 1','3 2 1=-1','3 2 1=1=1','3 2 '+'1=0 '*257])
    if b in (19,20):
        colors=isolate(desk/dirs[20]/'check.py')
        for n in range(6):
            hist=colors.enumerate_cube(n)
            yield 'count '+str(n),','.join(map(str,hist))
        if b==19:
            xs=[a for n in range(5)for a in c.query(n)]+[(17,'reserve',8,65535,131071),(17,'owner',1234,3456,120000)]
            for q in xs:
                for duplicate in (False,True):
                    cmd,answer=c.row(*q,duplicate)
                    yield cmd,join(answer)
            yield from invalid(['count 6','count 5 x','view 2 owner 4','view 1 reserve 1 C:0','view 0 bad 0 B:0','view 3 owner 1 A:3','view 3 owner 1 A:',''])
    if b==21:
        small,counts=c.cases(4)
        yield from small
        yield from invalid(['1','02','010','0007','1x','count 6','','0'*513])
        for n,hist in enumerate(counts):yield 'count '+str(n),','.join(map(str,hist))
    if b==22:
        # Independent editor by direct substitution in the set of complete tables.
        # Compare the essential-row count and minimum exclusion witness for each policy.
        for n in range(6):
            allrows=set(c.policies(n))
            need(len(allrows)==[1,2,6,38,990,395094][n],'coverage')
            for row in sorted(allrows):yield row,roof(row,n,allrows)
        for n in range(2,10):
            for spot in [None]+[1<<i for i in range(n)]:
                for flip in [False,True]:
                    row=c.table(n,spot,flip)
                    yield row,roof(row,n,None)
        yield from invalid(['','1','010','00x1','09','0'*513])
    if b==23:
        # Derive candidates by set comparison. Keep only duplicate-identical requests once.
        book={}
        def write(q,candidates):
            outcome=' '.join(sorted(candidates))if candidates else 'invalid'
            need(book.setdefault(q,outcome)==outcome,'request reused with changed answer')
        for n in range(2,10):
            for i in range(n):
                pair={c.candidate(n,i,b)for b in (False,True)}
                write(c.request(n,i),pair)
                write('shortest '+str(n)+' '+','.join(map(str,reversed(c.absent(n,i)))),pair)
                for j,v in product(range(n),range(2)):
                    write(c.request(n,i,j,v),[row for row in pair if int(row[1<<j])==v])
        for n in range(2,7):
            for ms in combinations([x for x in range(1<<n)if x.bit_count()==2],n-1):
                owners=[i for i in range(n)if set(ms)==set(c.absent(n,i))]
                write('shortest '+str(n)+' '+','.join(map(str,ms)),{c.candidate(n,i,f)for i in owners for f in [False,True]})
        for q in ['','shortest','2 3','unsigned 5 3,5,9,17','shortest 1 1','shortest 10 3',
         'shortest 2 3,','shortest 2 0','shortest 2 03','shortest -2 3','shortest 2 1',
         'shortest 2 3 2 1','shortest 2 3 0 2','shortest 2 3 0','shortest 2 3 0 0 0',
         'shortest 2 3 1 -1','shortest 2 3 1 ٠','shortest 2 3 01 0','shortest 3 3,3',
         'shortest 3 3,9','shortest 3 3,5,6','shortest 4 3,5','shortest 5 3,5,9,25',
         'shortest 9 3,5,9,17 00 0','shortest 9 3,5,9,17,33,65,129,513']:write(q,[])
        yield from book.items()

def roof(row,n,allrows):
    values=list(map(int,row))
    def editable(i):
        x=values[i]
        if allrows is not None:
            return any(row[:i]+str(v)+row[i+1:]in allrows for v in (x-1,x+1)if 0<=v<=i.bit_count())
        # Check the two possible edits against every incident edge for the larger examples.
        return any(all(0<=((v-values[i^(1<<j)]) if i>>j&1 else (values[i^(1<<j)]-v))<=1
                       for j in range(n))for v in (x-1,x+1)if 0<=v<=i.bit_count())
    frozen=[i for i in range(1,1<<n)if not editable(i)]
    needcount=len(row)-1-len(frozen)
    if not frozen:return str(needcount)+' all'
    center=frozen[0]
    def higher(k):return 2*values[center^(1<<k)]-(center^(1<<k)).bit_count()>2*values[center]-center.bit_count()
    up=[i for i in range(n)if higher(i)]
    down=[i for i in range(n)if i not in up]
    points=[center]+[center^(1<<a)^(1<<b) for a in up for b in down]
    need(len(set(points))==len(points)>=n and all(x==0 or x in frozen for x in points),'square')
    return join((needcount,len(up),len(down),','.join(map(str,points))))

def validate_conflict(request,expected,actual):
    if expected!='inconsistent':return actual
    fields=request.split()
    ledger=[tuple(map(int,x.split('=')))for x in fields[2:]]
    token=actual.split()
    if token[0]=='capacity':
        need(len(token)==2 and 0<=int(token[1])<len(ledger),'bad row index')
        row,g=ledger[int(token[1])]
        need(g>row.bit_count(),'false capacity')
    else:
        need(len(token)==6 and token[0]=='conflict','missing witness')
        i,j,meet,lo,hi=map(int,token[1:])
        need(0<=i<len(ledger) and 0<=j<len(ledger),'bad conflict indices')
        x,u=ledger[i];y,v=ledger[j]
        need(meet==x&y and lo==u-(x&~y).bit_count() and hi==v and lo>hi,'bad directed witness')
    return expected

def visit(rep,requests,answers):
    for i,(q,a)in enumerate(zip(requests,answers,strict=True)):
        rep.update((pack([q,a])+'\n').encode('ascii'))

def main(b):
    p=desk/dirs[b]
    sys.path.insert(0,str(p))
    import check
    if b!=23:need(Path(check.__file__).resolve()==p/'check.py','incorrect source')
    if common(b):
        prior,filename=common(b)
        need(sha(p/'rust'/filename)==sha(desk/dirs[prior]/'rust'/filename),'dependency drift')
    with contextlib.redirect_stdout(io.StringIO()):
        items=list(cases(b,check))
    counts=[24166,331,104213,48406,138582,13248,6,1050,396241,3892]
    need(len(items)==counts[b-14],(b,len(items)))
    req,ref=map(list,zip(*items,strict=True));del items
    names=[sources[b]] if b!=20 else ['desks','colors']
    expected=hashlib.sha256()
    visit(expected,req,ref)
    h=expected.hexdigest()
    probe={14:'merge 4 9 9 1 0 0',15:'4 9 12',16:'switch 4 9 17 70',17:'0 1 7 1 1 1 6 1',
           18:'3 2 3=2 6=0',19:'view 2 bad 0 A:0 B:0 B:1',20:'count 3',21:'01',
           22:'0101011101111112',23:'shortest 5 3,5,9,17 0 1'}[b]
    pos=req.index(probe)
    auxiliary=set()
    with TemporaryDirectory()as td:
        for level in (0,3):
            binaries=[build(td,p/'rust'/(stem+'.rs'),level)for stem in names]
            if b==17:
                catalog=build(td,p/'rust/catalog.rs',level)
                raw=send(catalog,['plan 4 9 '+str(i)for i in range(220)])
                need(raw==[','.join(map(str,row))for row in check.cases()],'plan ID binding')
            if b==20:
                colorRows=send(binaries[1],[])
                need(colorRows==[f'{n} {sum(map(int,s.split(",")))}'for n,s in enumerate(ref)],'even colors')
                auxiliary.add(hashlib.sha256(('\n'.join(colorRows)+'\n').encode()).hexdigest())
            for reverse in (False,True):
                observed=send(binaries[0],req[::-1] if reverse else req)
                if reverse:observed.reverse()
                if b==18:
                    obs=hashlib.sha256();visit(obs,req,observed);auxiliary.add(obs.hexdigest())
                    observed=[validate_conflict(q,e,v) for q,e,v in zip(req,ref,observed,strict=True)]
                if observed!=ref:
                    i=next(i for i,(e,v)in enumerate(zip(ref,observed,strict=True))if v!=e)
                    raise ValueError(('first difference',b,i+1,req[i],ref[i],observed[i]))
                observed[pos]='changed answer'
                need(next(i for i,(e,v) in enumerate(zip(ref,observed,strict=True))if v!=e)==pos,'fault locator')
    need(len(auxiliary)<=1,'auxiliary instability')
    print(pack(dict(b=b,folder=dirs[b],requests=len(req),unique=len(set(req)),digest=h,auxiliary=sorted(auxiliary),
      source={q.name:sha(q)for q in sorted((p/'rust').glob('*.rs'))},python=sha(p/'check.py'),
      control={'index':pos+1,'request':req[pos],'answer':ref[pos]},levels=[0,3],orders=['forward','reverse'])))

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Use compare.py N with one basket number in 14–23')
    main(int(sys.argv[1]))
