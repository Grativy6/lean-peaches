"""Examples, decision boundaries and deliberately changed handoffs."""
from gate import *
from tempfile import TemporaryDirectory
from subprocess import run
base='1,3,4,24'
peaks=[3,6,15,17,19,20,21,23,25,26,27,29,34,37,41,44,47,48,49,54,55,56,61]
five=[59,52,35,26,55]
def save(name,doc):
    dest=here/'examples'/name
    if '--seed'in sys.argv and not dest.exists():
        dest.parent.mkdir(exist_ok=True)
        with dest.open('x',encoding='utf8',newline='\n')as f:
            json.dump(doc,f,indent=2);f.write('\n')
    compare_report(dest,doc)
    return dest
def call(k,*args,script='gate'):
    p=run([sys.executable,'-B',str(here/(script+'.py')),*map(str,args)],capture_output=True,timeout=10)
    need(p.returncode==k and not p.stderr,(k,p.stdout[:100],p.stderr[:300]))
    data=json.loads(p.stdout)
    need(('error'in data)==(k==2),'diagnostic')
    return data
def check():
    for name,r,w,s,e,k in [
        ('threshold',base,'1','bend','closed',0),('inset',base,'1','bend','room',1),
        ('open-rules',base,'1','ask','ask',3),('parallel','square','0','bend','closed',1),
        ('outside','square','1/64','bend','room',0),('edge','0,1,2,27','47/209','bend','closed',0),
        ('deep','14,26,52,59','1','bend','closed',1),('straight','2,11,22,57','899/1396','line','closed',0)]:
        path=save(name+'.json',rule(r,w,s,e))
        call(k,r,w,s,e,'--compare',path)
    for name,r,w,k in [('joint',base,'1',0),('parallel-arms','square','0',1),('distant','square','1/64',0)]:
        path=save(name+'.json',report(chosen(r),Q(w)))
        call(k,r,w,'--compare',path,script='four')
    print('PASS 8 rule examples and 3 geometric reports, with both positive and negative verdicts')
    for i in peaks:
        ids=[1,i,4,24]
        for idx in permutations(ids):
            xs=[P[j]for j in idx];key=price(xs)
            need(key==(idx.index(4),1,1),'wrong threshold')
            need(not possible(key,Q(999999,1000000)),'bad strict decision')
            cover(xs,Q(1),key)
        row=','.join(map(str,ids))
        need(rule(row,'1','bend','closed')['verdict']=='yes'and rule(row,'1','bend','room')['verdict']=='no','unit')
    print('PASS 23 edge cases in all 24 orders, explicit contacts, equality, strictness and a millionth below')
    for a,b,c,p in [(1,-1,24,4),(37,-1,44,49)]:
        def eligible(t):
            return all(det(P[i],P[j],P[p])>=span(P[i],P[j])>0 for i,j in [(a,t),(t,c),(c,a)])
        need([i for i in range(62)if eligible(i)]==(peaks if a==1 else []),'fourth choices')
    print('PASS 62 possible extensions of each triple, 23 and zero')
    for t in combinations(five,4):
        need(report([P[i]for i in t],Q(1))['oneBend']['fits'],'subset')
    for t in combinations(five,3):
        need(single([P[i]for i in t])[0]>1,'three on a line')
    print('PASS all five deletions fit, all ten triples fail the line test')
    for w in ['1/64','1/1000000','1/999999999']:
        v=report(chosen('square'),Q(w))['oneBend']
        need(v['fits']and not v['attained']and max(map(lambda x:abs(Q(x)),v['witness']['joint']))>1/Q(w),'far')
    print('PASS the square with a remote finite joint for three positive widths')
    file=here/'examples/threshold.json'
    for r,w,s,e in [(base,'2','bend','closed'),(base,'1','bend','room'),(base,'1','line','closed'),
                     (base,'1','pair','closed'),('1,6,4,24','1','bend','closed'),(base,'1','ask','closed')]:
        call(2,r,w,s,e,'--compare',file)
    obj=json.loads(file.read_bytes())
    with TemporaryDirectory()as td:
        path=Path(td)/'bad.json'
        for key,value in [('field','other'),('cases',[]),('verdict','no'),('side',1),('side','2/2'),('extra','')]:
            path.write_text(json.dumps({**obj,key:value}))
            call(2,base,'1','bend','closed','--compare',path)
        for tweak in ['1','1.0','true,"fits":true','NaN','"true"']:
            path.write_text(json.dumps(obj).replace('"fits": true','"fits": '+tweak))
            call(2,base,'1','bend','closed','--compare',path)
        alt=json.loads((here/'examples/joint.json').read_bytes())
        alt['oneBend']['witness']['contacts'][0][0]='0'
        path.write_text(json.dumps(alt))
        call(2,base,'1','--compare',path,script='four')
    print('REJECT 18 changed handoffs including a relabeled approval, duplicate field, wrong witness and truth as 1')
    call(0,base,'2/2','bend','closed','--compare',file)
    for args in [('0,1','1','bend','closed'),('0,1,2,62','1','bend','closed'),(base,'0','other','room'),(base,'1','bend','?')]+[(base,w,'bend','room')for w in ['-1','1/0','5001','1e0','1/1000000000']]:
        call(2,*args)
    print('PASS equivalent input reduced to canonical width. REJECT 9 malformed or out-of-range requests')
if __name__=='__main__':check()
