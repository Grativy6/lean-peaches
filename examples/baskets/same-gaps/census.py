"""Every set of four on the field, plus a small independent grid with repeats."""
from four import *
from collections import Counter
from itertools import combinations_with_replacement
import struct,subprocess,tempfile,os
program=here/'supports.rs'
files=[csvfile,program,here/'four.py',here/'census.py']
fields=[('field',P),('grid',[(i,j)for i in range(-2,3)for j in range(-2,3)])]
def args(label,n):
    return (combinations if label=='field'else combinations_with_replacement)(range(n),4)
def raw(xs):
    return bytes([len(xs)])+b''.join(struct.pack('<hh',x,y)for x,y in xs)
def code(xs):
    return struct.pack('<BQI',*price(xs))
def nearest(xs):
    n=len(xs)
    need(n==62,'crosswalk fixture')
    return sum(1 for t in combinations(xs,3)if abs(det(*t))<=max(span(x,y)for x,y in combinations(t,2)))

def compute(label,xs):
    out=bytearray();order=bytearray();hits=Counter();freq=Counter()
    high=Q(0);low=None;record=[];positions=Counter();changes=[];probes=[]
    for j,q in enumerate(args(label,len(xs))):
        row=[xs[t]for t in q]
        tag,num,den=key=price(row)
        out.extend(struct.pack('<BQI',*key));order.extend(bytes(q))
        if tag==4:kind='zero'
        elif tag==5:kind='open'
        else:
            kind='large'if num>den else 'equal'if num==den else 'small'
            p=Q(num,den)
            if p>high:high=p;record=list(q)
            if low is None or p<low:low=p
            positions[q[tag]]+=1
            if p<=1:
                freq[str(p)]+=1
                if kind=='equal':changes.append(list(q))
        hits[kind]+=1
        # Directly compare the ordered four-point criterion and verify attainable contacts.
        if label=='grid'or j%311==0 or kind in ('small','equal'):
            d=Q(num,den)if tag!=5 else Q(1,17)
            a=report(row,d)
            need(a['oneBend']['fits'],'positive contact')
            if tag<4:need(not possible(key,d*Q(1000000-1,1000000)),'boundary')
            if tag==5:need(not possible(key,Q(0)),'open infimum')
            probes.append(j)
    first=next(j for j in range(len(order)//4)if out[13*j]<4)
    data=dict(total=len(order)//4,states=dict(hits),witnessChecks=len(probes),firstPositive=str(low),
        maximum=str(high),widest=record,atOne=changes,mostOftenInside=positions.most_common(5),
        atOrBelowOne=sorted(freq.items(),key=lambda x:Q(x[0])))
    return bytes(order),bytes(out),data,first
def run(program,header,order,expected,first):
    for rev in [False,True]:
        if rev:
            cmd=bytearray(len(order))
            for i in range(4):cmd[i::4]=order[i::4][::-1]
        else:cmd=order
        r=subprocess.run([program],input=header+cmd,capture_output=True,timeout=220,check=True)
        need(not r.stderr and len(r.stdout)==len(expected),'length')
        got=bytearray(r.stdout)
        if rev:
            for i in range(13):got[i::13]=got[i::13][::-1]
        def difference():
            if got==expected:return None
            return next(i//13 for i,(a,b)in enumerate(zip(got,expected,strict=True))if a!=b)
        bad=difference()
        if bad is not None:
            idx=13*bad
            raise ValueError((list(order[4*bad:4*bad+4]),struct.unpack_from('<BQI',expected,idx),struct.unpack_from('<BQI',got,idx)))
        got[13*first+1]^=1
        need(difference()==first,'changed fraction was not caught')
def examine():
    trials=[(label,raw(xs),*compute(label,xs))for label,xs in fields]
    header=trials[0][1];errors=[b'',b'\0',b'\3\1\2',header+b'\1',header+bytes([0,1,2,62])]
    with tempfile.TemporaryDirectory()as td:
        for level in [0,3]:
            exe=Path(td)/('supports'+str(level)+('.exe'if os.name=='nt'else''))
            subprocess.run(['rustc','--edition=2021','-C','overflow-checks=yes','-C',f'opt-level={level}','-Dwarnings',program,'-o',exe],check=True,timeout=120)
            for name,head,order,out,counts,first in trials:run(exe,head,order,out,first)
            for cmd in errors:
                r=subprocess.run([exe],input=cmd,capture_output=True,timeout=40)
                need(r.returncode!=0 and b'bad table'in r.stderr and not r.stdout,'incorrect framing')
    name,head,order,out,counts,j=trials[0]
    digest=hashlib.sha256()
    for name,head,idx,got,*_ in trials:
        digest.update(head);digest.update(idx);digest.update(got)
    return dict(b=70,folder='one-bend',levels=[0,3],orders=['forward','reverse'],
        requests=sum(t[4]['total']for t in trials)+len(errors),invalid=len(errors),digest=digest.hexdigest(),
        source={p.name:sha(p)for p in files},details={**{t[0]:t[4]for t in trials},'triples':nearest(P)},
        control=dict(index=j+1,request=','.join(map(str,order[4*j:4*j+4])),answer=str(struct.unpack_from('<BQI',out,13*j))))
if __name__=='__main__':
    obj=examine()
    data=(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
    if '--check'in sys.argv:need(data==(here/'results/census.json').read_bytes(),'saved census differs')
    sys.stdout.buffer.write(data)
