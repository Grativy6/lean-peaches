"""Use questions supplied independently of the downloaded JSON answers."""
from ticket import *
from tempfile import TemporaryDirectory
import subprocess
def invoke(code,*args):
    r=subprocess.run([sys.executable,'-B',here/'ticket.py',*map(str,args)],capture_output=True,timeout=15)
    need(r.returncode==code and not r.stderr,(args,r.returncode,r.stderr[:105]))
    need(('error'in json.loads(r.stdout))==(code==2),'response')
def check():
    count=0;labels=bytearray();full=hashlib.sha256();winners=[];optimal=[]
    for m in range(16384):
        row=select(m);labels.append(int(row['allowed']))
        full.update((pack(row)+'\n').encode())
        if row['allowed']and row['allPrints']:
            winners.append(m)
            if row['missing']==7:optimal.append(m)
    cert=read(here/'results/plans.json')['details']
    need(hashlib.sha256(labels).hexdigest()==cert['planHash']and cert['optimal']==optimal and len(winners)==9,'plan capture')
    need(sum(labels)==2187 and min(select(k)['missing']for k in winners)==7,'price')
    print('PASS 16384 plans',full.hexdigest(),sum(labels),'compatible',len(winners),'preserve all digits',optimal)
    full=hashlib.sha256()
    failures=[]
    for i in range(-15,16):
        for name in curves:
            for rule in ['five','six','separate','same']:
                p=simultaneous(epoch+i,name,rule);count+=1
                if not p['allowed']:failures.append((i,name,rule))
                full.update((pack(p)+'\n').encode())
    need(failures==[(0,'mixed','same')],'unexpected neighborhood result')
    print('PASS',count,'timestamp reports',full.hexdigest(),'one failure',failures)
    need(window(10)[0]>window(10)[1]and window(11)==(epoch,epoch),'decimal trigger')
    examples=here/'examples'
    if '--seed'in sys.argv:examples.mkdir(exist_ok=True)
    cases=[('before',-1,'mixed','same'),('miss',0,'mixed','same'),('after',1,'mixed','same'),
       ('original',0,'early','same'),('second',0,'late','same'),('either',0,'mixed','separate'),
       ('five',0,'mixed','five'),('six',0,'mixed','six')]
    for name,t,c,s in cases:
        path=examples/(name+'.json');p=simultaneous(epoch+t,c,s)
        if '--seed'in sys.argv and not path.exists():
            with path.open('x',newline='\n')as f:json.dump(p,f,indent=2);f.write('\n')
        compare_report(path,p)
        invoke(int(not p['allowed']),'ticket',epoch+t,c,s,'--compare',path)
    for m in [16383,4434,0,*optimal]:
        path=examples/f'plan{m}.json';p=select(m)
        if '--seed'in sys.argv and not path.exists():
            with path.open('x',newline='\n')as f:json.dump(p,f,indent=2);f.write('\n')
        compare_report(path,p)
        invoke(int(not p['allowed']),'cuts',m,'--compare',path)
    print('PASS 15 stored reports and recipient comparisons')
    for name,_,_,_ in cases:
        if name!='miss':invoke(2,'ticket',epoch,'mixed','same','--compare',examples/(name+'.json'))
    for m in optimal[1:]:invoke(2,'cuts',optimal[0],'--compare',examples/f'plan{m}.json')
    p=simultaneous(epoch,'mixed','same')
    with TemporaryDirectory()as td:
        path=Path(td)/'bad.json'
        for key,val in [('allowed',0),('allowed',True),('tick',float(epoch)),('curve','late'),('scale',10),('more',None),('intersection',p['six'])]:
            path.write_text(json.dumps({**p,key:val}))
            invoke(2,'ticket',epoch,'mixed','same','--compare',path)
        path.write_text('{"allowed":false,'+json.dumps(p)[1:])
        invoke(2,'ticket',epoch,'mixed','same','--compare',path)
    for args in [('cuts',-1),('cuts','0.0'),('cuts',16384),('cuts','00'),('ticket',epoch,'mixed'),('ticket',epoch,'new','same'),('ticket',0,'early','same'),('ticket',epoch,'late','join')]:
        invoke(2,*args)
    print('REJECT 18 wrong reports and 8 unsupported requests')
if __name__=='__main__':check()
