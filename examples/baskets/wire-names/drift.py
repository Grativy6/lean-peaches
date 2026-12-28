"""Retain the first disagreement. Compare the two Python versions to the real Rust byte stream."""
from wirecheck import *
import survey as first
def signs(S):
    return [sum(1<<j for j,m in enumerate(S)if (m>>i)&1)for i in range(11)]
def why(r):
    sig=tuple(sum(8**pairs(x,y)for y in r)for x in r)
    errors=[]
    for p in candidates(sig):
        def size(seq):return intersection(r[i]for i in seq).bit_count()
        if not all(size(s)==size(t)for s,t in first.needed(p)):continue
        bad=[dict(start=s,end=t,left=size(s),right=size(t))for s,t in needed(p)if size(s)!=size(t)]
        if bad:errors.append(dict(order=p,missing=bad))
    return errors
def inspect():
    summary={};w=inventory()
    with TemporaryDirectory()as td:
        exe=Path(td)/('replay'+('.exe'if os.name=='nt'else''))
        subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C','opt-level=3',
             here/'wires.rs','-o',exe],check=True,timeout=100)
        for n in (4,5):
            p=subprocess.run([exe],input=request(n,w),capture_output=True,timeout=160,check=True)
            expected=p.stdout
            initial,_=first.all_cases(w,n)
            changed=Counter();early={};firstCases=[]
            for j,(x,y,rs)in enumerate(zip(initial,expected,combinations(w,n),strict=True)):
                if x==y:continue
                need(x>y and x//128==y//128 and (y&127)>0,'order invariant')
                changed[x,y]+=1
                if not early or ('unique'in early)==False and (y&127)==1:
                    key='any'if not early else'unique'
                    item=dict(index=j,rows=rs,original=x,correct=y,signatures=signs(rs),omissions=why(rs))
                    early[key]=item
                    need(len(item['omissions'])==x-y,'extra permutations')
                    if (y&127)==1:early['unique']=item
                if len(firstCases)<8:firstCases.append(j)
            if n==5:
                r=early['any']['rows']
                def invoke(S):
                    return subprocess.run([exe],input=request(len(S),S),capture_output=True,timeout=10,check=True).stdout
                need(invoke(r)==all_cases(r,5)[0]!=first.all_cases(r,5)[0],'isolated')
                for order in combinations(r,4):
                    need(invoke(order)==all_cases(order,4)[0]==first.all_cases(order,4)[0],'drop a row')
            summary[n]=dict(before=stats(initial),after=stats(expected),total=sum(changed.values()),
                decisions=sum(k for (x,y),k in changed.items()if (y&127)==1),first=early,
                cases=firstCases,changes=[[x,y,k]for (x,y),k in sorted(changed.items())])
    need(summary[4]['total']==0 and summary[5]['total']>0,'scope')
    d=dict(format='wire-disagreement/1',b=94,bySize=summary,source={p.name:sha(p.read_bytes())for p in [
        here/'drift.py',here/'survey.py',*inputs()]})
    d['digest']=sha(pack(d).encode())
    return d
if __name__=='__main__':
    s=(pack(inspect())+'\n').encode()
    if '--check'in sys.argv:need(s==(here/'results/drift.json').read_bytes(),'drift report')
    sys.stdout.buffer.write(s)
