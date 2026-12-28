"""Check all choices, including a changed receipt with an unchanged verdict."""
from carry import *
from compare import read_json,pack,digest
import subprocess,hashlib
from tempfile import TemporaryDirectory
def check_cli(code,*args):
    p=subprocess.run([sys.executable,'-B',here/'carry.py',*map(str,args)],timeout=20,capture_output=True)
    need(p.returncode==code and not p.stderr,(args,p.returncode,p.stderr[:220]))
    need(('error'in json.loads(p.stdout))==(code==2),'diagnostic')
def examples():
    folder=here/'examples'
    if '--seed'in sys.argv:folder.mkdir(exist_ok=True)
    for n,a,b,m in [('lost',10,11,0),('three',10,11,168),('four',10,11,170),('skip-R',10,11,728),
        ('tilt',10,11,122),('every',7,8,1023),('one-less',7,8,1022),('five',7,11,174),
        ('replace-Q',7,11,247),('clock8',8,11,186),('clock9',9,11,190)]:
        path=folder/(n+'.json');out=report(a,b,m)
        if '--seed' in sys.argv and not path.exists():
            with path.open('x',encoding='utf8',newline='\n')as f:json.dump(out,f,indent=2);f.write('\n')
        compare_report(path,out)
        check_cli(int(out['verdict']!='forced'),a,b,m,'--compare',path)
    print('PASS eleven stored questions and typed replay')
    p=folder/'four.json'
    for m in (0,168,184,232,680):check_cli(2,10,11,m,'--compare',p)
    with TemporaryDirectory()as td:
        path=Path(td)/'bad'
        d=read_json(p)
        for k,v in [('earlier',d['latest']),('kept',True),('price',4.0),('price',True),('format','v2'),('after',10),('verdict','ellipse'),('tiltedDelta',d['tiltedLead'])]:
            path.write_text(json.dumps({**d,k:v}));check_cli(2,10,11,170,'--compare',path)
        path.write_text('{"kept":170,'+p.read_text()[1:]);check_cli(2,10,11,170,'--compare',path)
    for sample in [(10,11,1),(10,11,-1),(7,12,0),(7,7,0),(8,11,64),(8,9,'001'),(9,11,'1e2')]:check_cli(2,*sample)
    print('REJECT 14 wrong handoffs, including three other minimum winners. REJECT 7 invalid requests')
def test():
    expected=read_json(here/'results/kept.json')['details']
    stats=[];count=0;h=hashlib.sha256()
    for t in expected['transitions']:
        a,b=t['before'],t['after']
        f,active,o=setup(a,b)
        need(t['active']==active,'active')
        wins=[]
        for m in range(1024):
            if m&~active:continue
            out=report(a,b,m);count+=1
            h.update((pack(out)+'\n').encode())
            if out['verdict']=='forced':wins.append(m)
            need((out['verdict']=='forced')==any(w&m==w for w in t['minimal']),'upward closure')
        price=min(m.bit_count()for m in wins)
        best=[m for m in wins if m.bit_count()==price]
        need(len(wins)==t['won']and best==t['cheapest']and price==t['price'],'price')
        if b<11:
            need(wins==[1023],'forced every bit')
            continue
        def missing(i):
            candidates=[m for m in wins if not (m>>i&1)]
            return min((m.bit_count(),m)for m in candidates)
        forced=sum(1<<i for i in range(10)if all(m>>i&1 for m in best))
        alt=[missing(i)for i in (3,5,7)]
        need(forced==168 and min((m&168).bit_count()for m in wins)==2,'three middle heights')
        need(all(c==(5 if a==10 else 7)for c,m in alt),'alternate prices')
        stats.append([a,b,price,len(best),alt])
    need(count==expected['subsets']==8320,'count')
    print('PASS all',count,'reports',h.hexdigest())
    print('PASS the common minimum core is exactly 168. No two center heights may go.')
    for s in stats:print('saving an old choice',s)
    examples()
if __name__=='__main__':test()
