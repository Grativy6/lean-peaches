"""Recheck the ellipse with a five-place and six-place clash. Run from the companion folder."""
from contrast import here,sha,need,read,H,RIVAL,raw,inside,value,x0,y0
from tempfile import TemporaryDirectory
from pathlib import Path
import sys,os,subprocess,shutil,csv,re
from verify import imports
ledger=read(here/'mix/inventory.json')
modules=ledger['modules']
def common():
    need(len(ledger['names'])==len(set(ledger['names']))==39,'proof inventory')
    need(ledger['time']=='59419113615/100000000000'and ledger['edge']==[x0,y0],'time')
    x,y,z=raw(59419113615,10**11)
    need([(inside(x,z,j),inside(y,z,j))for j in [5,6]]==[(84469454,-8635214),(844694545,-86352135)],'print')
    need(value(H,x0,y0)>0>value(RIVAL,x0,y0),'corner')
    with (here/'mix/strips.csv').open()as f: rows=[tuple(map(int,q))for q in list(csv.reader(f))[1:]]
    sections=[[q[1:]for q in rows if q[0]==j]for j in range(7)]
    need(sum(len(v)for v in sections)==len(rows)==918 and sum(h-l+1 for _,l,h,*_ in rows)==502160,'grid')
    for v in sections:need(all(a[1]+1==b[0]for a,b in zip(v,v[1:])),'row gap')
    def tree(seq):
        if len(seq)==1:
            _,_,a,m,b=seq[0]
            return f'(leaf {a} {m} '+(str(b)if b>=0 else f'({b})')+')'
        j=len(seq)//2
        return f'(join ({seq[j-1][1]}) {tree(seq[:j])} {tree(seq[j:])})'
    keys={}
    for lang,ext in [('lean','.lean'),('rocq','.v')]:
        names=[]
        for n in modules:
            f=here/lang/(n+ext);s=f.read_text(encoding='utf8')
            need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',s,re.I),f.name)
            names.extend(n+'.'+k for k in re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',s))
            if n=='PairStrips':
                for key,p in [('original',H),('rival',RIVAL)]:
                    part=s.split(key+' : Curve :=')[1].split('\n\n')[0]
                    need(tuple(map(int,re.findall(r'-?\d+',part)))==p,(key,n))
            if n=='PairLedger':
                for i,g in enumerate(sections):
                    txt=s.split('range'+str(i)+' : Cover :=')[1].split('\n\n')[0].strip().rstrip('.')
                    need(' '.join(txt.split())==tree(g),i)
                    need(f'check {10**i} ({g[0][0]}) ({g[-1][1]}) range{i} = true'in s,i)
            print('Source',f.name,sha(f),flush=True)
        expect=ledger['names']
        need(set(names)==set(expect)and len(names)==len(expect),(lang,set(names)^set(expect)))
        keys[lang]=names
    print('PASS paired inventory, inputs, 918 strip leaves, 7 proof trees, one crossing time. Compare theorem meanings separately.',flush=True)
    return keys

def variants(lean):
    return [
      ('Overlap','59419113615 / 100000000000','59419113614 / 100000000000','exact_prints'),
      ('Overlap','844694545','844694546','exact_prints'),
      ('Overlap','(-8635214)','(-8635215)','exact_prints'),
      ('Overlap','1689389090 /','1689389091 /','signed_law'),
      ('Overlap','59419113614 < 100000000000','59419113615 < 100000000000','time_band'),
      ('Overlap','59419113616 := by'if lean else'59419113616.','59419113615 := by'if lean else'59419113615.','time_band'),
      ('Overlap','j=59419113615','j=59419113616','tick_law')]

def replay(lang,keys,control=False):
    lean=lang=='lean'
    ext='.lean' if lean else '.v'
    libs=imports() if lean else []
    with TemporaryDirectory()as temp:
        path=Path(temp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(path),*libs]))
        def run(*cmd,fail=False,stdout=subprocess.PIPE):
            p=subprocess.run(cmd,cwd=path,env=env,timeout=6500,stdout=stdout,stderr=subprocess.PIPE)
            txt=((p.stdout or b'')+p.stderr).decode('utf8','replace')
            need(p.returncode>0 if fail else p.returncode==0,(cmd,txt[:510],txt[-520:]))
            if fail:need(not re.search(r'unknown (identifier|module|constant)|not found|timed out|timeout|heartbeats|unknown namespace|syntax error|memory exhausted|stack overflow|invalid field|interrupted',txt,re.I),(cmd,txt[:330]))
            else:need(not re.search(r'warning[: ]|\badmitted\b|sorryAx',txt,re.I),txt[:150])
            return txt
        def build(n,fail=False):
            if lean:return run('lean','-j2','-DwarningAsError=true','-o',n+'.olean',n+ext,fail=fail)
            return run('rocq','c','-q',n+ext,fail=fail)
        print(run('lean'if lean else'rocq','--version').strip(),flush=True)
        if lean:shutil.copyfile(here/'lean/lean-toolchain',path/'lean-toolchain')
        for n in modules:
            shutil.copyfile(here/lang/(n+ext),path/(n+ext))
            print('Building',n,flush=True)
            build(n)
        if control:
            for n,old,new,target in variants(lean):
                s=(path/('Pair'+n+ext)).read_text()
                need(old in s,(n,old))
                bad=s.replace(old,new,1)
                (path/('Test'+ext)).write_text(bad)
                err=build('Test',True)
                loc=int(re.search(r'Test\.lean:(\d+):'if lean else r'Test\.v", line (\d+),',err)[1])
                hit=[v.split()[1]for v in bad.splitlines()[:loc]if v.startswith(('theorem ','Theorem '))]
                need(hit and hit[-1]==target,(n,loc,err[:208]))
                print('REJECT',lang,n,old,'->',new,'at',target,loc,flush=True)
        if lean:
            (path/'Inspection.lean').write_text('import PairOverlap\n'+''.join('#print axioms '+k+'\n'for k in keys))
            lines=build('Inspection').strip().splitlines()
            for k,row in zip(keys,lines,strict=True):
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
                need(m and m[1]==k and set(m[2].split(', ')if m[2]else [])<={'propext','Classical.choice','Quot.sound'},row)
                print(row)
            dest=path/'export.ndjson'
            with dest.open('xb')as out:run('leanexport','Inspection','--',*keys,stdout=out)
            fingerprint=sha(dest)
            need('Lean default kernel accepts'in run('leanchecker','--from-export',str(dest)),'kernel')
            print('PASS leanchecker',fingerprint,flush=True)
            logs=run('lean4lean','-v','--import',str(dest))
            covered={s.split('adding thmDecl ',1)[1].split()[0]for s in logs.splitlines()if'adding thmDecl 'in s}
            need(set(keys)<=covered and fingerprint==sha(dest),'export coverage')
            print('PASS lean4lean on same export',fingerprint)
        else:
            (path/'Inspection.v').write_text('Require '+' '.join(modules)+'.\n'+''.join(
                'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n'for k in keys))
            lines=build('Inspection').split('CHECK ')[1:]
            allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep','ClassicalDedekindReals.sig_not_dec'}
            for key,r in zip(keys,lines,strict=True):
                name,report=r.split('\n',1)
                need(key==name.strip(),key)
                if 'Closed under the global context'in report:need(report.strip()=='Closed under the global context',key)
                else:
                    found=set(re.findall(r'(?m)^([\w.]+)\s*:',report.split('Axioms:',1)[1]))
                    need(found and found<=allowed and not key.startswith(('PairLedger.','PairVertex.','PairWholeGrid.')),(key,found))
                print(key,report.strip())
            print('PASS Rocq assumptions',flush=True)
            run('rocqchk','-silent','Inspection')
            print('PASS rocqchk including real dependencies')
        print('PASS',lang,len(keys),'named results')
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=('lean','rocq','sources'))
    p.add_argument('--mutate',action='store_true')
    args=p.parse_args()
    table=common()
    for lang in ('lean','rocq'):
        if args.only in (None,lang):replay(lang,table[lang],args.mutate)
