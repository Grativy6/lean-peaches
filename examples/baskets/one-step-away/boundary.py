"""Challenge the boundary reader against the existing two-office Rust evaluator."""
from readers import here,desk,build,send,need,TemporaryDirectory,hashlib,visit,emit,sha
from review import review,decode,at,TITLE,V
import json
def one(exe,layout,i,rep):
    rows=layout*2
    case=review(dict(format=TITLE,rows=rows,cut=i))
    chunks=(rows[:i],rows[i:])
    q=[]
    for r in chunks:
        terms=['%d=%d'%(x,x.bit_count()//2) for x in r]
        q+=[' '.join(['hold','7',str(s),'0','0',*terms])for s in V]
    a=send(exe,q);visit(rep,q,a)
    seen=[]
    for start in (0,128):
        hold=[int(x.split()[-1])for x in a[start:start+128]if x.startswith('ok ')]
        need(len(hold)==128,'Rust refusal')
        w=max(hold)
        seen.append(dict(reserve=w,firstView=hold.index(w),overLimit=sum(t>1 for t in hold)))
    ok=max(item['reserve']for item in seen)<=1
    item=case['examplePass'if ok else'exampleFailure']
    need(item==dict(cut=i,safe=ok,first=seen[0],second=seen[1]) and ok==(i==15),case)
def run():
    checks={}
    for name,want in [('balanced','safe'),('shifted','fails'),('unknown','open'),('counterfeit','fails')]:
        obj=decode((here/'examples'/(name+'.json')).read_bytes())
        checks[name]=review(obj)
        need(checks[name]['status']==want,name)
    need(checks['shifted']['exampleFailure']['second']==dict(reserve=3,firstView=7,overLimit=8),'shift')
    obj=decode((here/'examples/unknown.json').read_bytes())
    malformed=[None,{},dict(obj,cut=31),dict(obj,cut=False),dict(obj,rows=[0]*29),dict(obj,rows=[0]*29+[128]),dict(obj,extra=1),dict(obj,format='unscoped')]
    for data in malformed:
        try:review(data)
        except ValueError:continue
        raise ValueError('accepted malformed object')
    for raw in [b'{"cut":15,"cut":16}',b' '*8193]:
        try:decode(raw)
        except ValueError:continue
        raise ValueError('accepted invalid bytes')
    roster=here/'results/rows22.json'
    layouts=json.loads(roster.read_bytes())['layouts']
    need(len(layouts)==30,'coverage')
    rep=hashlib.sha256()
    with TemporaryDirectory()as tmp:
        exe=build(tmp,desk/'quiet-line/reader.rs',3)
        for layout in layouts:
            for k in range(31):one(exe,layout,k,rep)
            need(review(dict(format=TITLE,rows=layout*2,cut=None))['passing']==[15],'boundary')
    emit(dict(controls=checks,malformed=10,digest=rep.hexdigest(),layouts=30,cuts=31,parcels=2,views=128,
            requests=30*31*2*128,source={p.name:sha(p) for p in [roster,here/'boundary.py',here/'review.py',desk/'quiet-line/reader.rs']}),'boundary.json')
if __name__=='__main__':run()
