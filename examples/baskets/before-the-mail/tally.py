"""Measure length changes of every B67 plan against the smallest local cost."""
from itertools import combinations
from compare import here,desk,sha,pack,TemporaryDirectory,hashlib,subprocess,need,os,sys
from orders import source,events
old=desk/'nine-places/placements.rs'
files=[old,here/'tally.rs.in',here/'tally.py',here/'orders.py',here/'compare.py']
def supports():
    nodes=sorted(source)
    tag={w:1<<i for i,w in enumerate(nodes)}
    sing=[[w for w in event if len(source[w])==1]for event in events]
    need(all(len(row)==4 for row in sing),'four singleton messages')
    # A and H have one heavy and three ordinary singletons apiece.
    need(sing[0][0]==events[0][0]and sing[7][0]==events[7][0],'heavy positions')
    for x in sing[0][1:]:
        for y in sing[7][1:]:
            both=tag[x]|tag[y]
            yield both,both
    # Index all disjoint sets by count, then ascending received word.
    menu=[w for w in nodes if len(source[w])==2 and set(source[w]).issubset({1,2,3,4,5,6})]
    need(len(menu)==24,'internal pairs')
    allcost=[]
    for rank in range(4096):
        marks=[tag[row[0 if i in (0,7)else (rank//(4**(i-1)))%4]]for i,row in enumerate(sing)]
        allcost.append(sum(marks))
    count=[]
    for n in range(4):
        ways=0
        for group in combinations(menu,n):
            ends=set().union(*(source[x]for x in group))
            if len(ends)!=2*n:continue
            added=sum(tag[x]for x in group)
            affected=sum(tag[x]for i in ends for x in sing[i])
            for single in allcost:
                yield added|single,single & ~affected
            ways+=1
        count.append(ways)
    need(count==[1,24,120,64],count)
def records():
    data=bytearray()
    unique=set()
    for x,y in supports():
        need(0<=y<=x and y&x==y,'two added questions need the first')
        unique.add(x)
        data.extend(x.to_bytes(14,'little')+y.to_bytes(14,'little'))
    need(len(data)==28*len(unique)==28*856073,'coverage or repeated support')
    return bytes(data)
def matches(got,expected,reverse):
    need(len(got)==len(expected),'length')
    if not reverse and got==expected:return None
    for i in range(0,len(got),28):
        j=len(got)-28-i if reverse else i
        if expected[i:i+28]!=got[j:j+28]:return i//28+1
    return None

def experiment():
    expected=records()
    template=(here/'tally.rs.in').read_bytes()
    raw=old.read_bytes()
    need(template.count(b'@@ORIGINAL@@')==1,'template')
    combined=template.replace(b'@@ORIGINAL@@',raw)
    need(combined.count(raw)==1,'embedding')
    probe=427301
    with TemporaryDirectory() as td:
        d=type(here)(td);s=d/'tally.rs';s.write_bytes(combined)
        for level in (0,3):
            exe=d/('price'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',s,'-o',exe],check=True,timeout=150)
            for rev in [False,True]:
                r=subprocess.run([exe,'--backward'if rev else'--forward'],check=True,capture_output=True,timeout=300)
                need(not r.stderr,r.stderr[:210])
                need(matches(r.stdout,expected,rev)is None,'support mismatch')
                broken=bytearray(r.stdout)
                broken[(856073-probe if rev else probe-1)*28]^=1
                need(matches(broken,expected,rev)==probe,'missed changed plan')
                del broken,r
    return dict(b=67,folder='nine-places',requests=856073,invalid=0,levels=[0,3],orders=['forward','reverse'],
        source={p.name:sha(p)for p in files},digest=hashlib.sha256(expected).hexdigest(),
        bridge=hashlib.sha256(combined).hexdigest(),control=dict(index=probe,request=str(probe),answer=expected[28*(probe-1):28*probe].hex()),
        details=dict(placements=856073,held=112,first=9,other=856064,distinctSupports=856073,cells=856073*112,bytes=len(expected)))
if __name__=='__main__':
    obj=experiment();data=(pack(obj)+'\n').encode()
    if '--check'in sys.argv:need(data==(here/'results/rows67.json').read_bytes(),'saved answer changed')
    sys.stdout.buffer.write(data)
