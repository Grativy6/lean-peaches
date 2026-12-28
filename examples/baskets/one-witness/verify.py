"""Old ellipse, new cuts. Check all public names and audit the four layers of evidence."""
from grid import here,sha,need,read,H,EARLY,G
from tempfile import TemporaryDirectory
from pathlib import Path
import sys,os,subprocess,shutil,csv,re
ledger=read(here/'inventory.json')
modules=ledger['modules']
def files():
    return [here/x for x in ('grid.py','inventory.json','strips.csv','mathlib.json','lean/lean-toolchain')]+[
        here/lang/(s+ext)for lang,ext in [('lean','.lean'),('rocq','.v')]for s in modules]
def common():
    need(ledger['grid']==G==2000000 and len(set(ledger['names']))==len(ledger['names'])==91,'scope')
    es=ledger['conflicts'];need(len(es)==7 and len({z for t in es for z in t})==14,'pairs')
    with (here/'strips.csv').open()as f:strips=[tuple(map(int,row))for row in list(csv.reader(f))[1:]]
    sections=[]
    for r in strips:
        if not sections or len(sections[-1])==135 or sections[-1][-1][1]+1!=r[0]:sections.append([])
        sections[-1].append(r)
    need(len(strips)==1175 and len(sections)==14,'strips')
    need(sum(b-a+1 for a,b,*_ in strips)+7==903855,'rows')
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
            if n=='OldLattice':
                for key,p in [('original',H),('rival',EARLY)]:
                    part=s.split(key+' : Curve :=')[1].split('\n\n')[0]
                    need(tuple(map(int,re.findall(r'-?\d+',part)))==p,(key,n))
            if n=='OldFence':
                for i,g in enumerate(sections):
                    txt=s.split('range'+str(i)+' : Cover :=')[1].split('\n\n')[0].strip().rstrip('.')
                    need(' '.join(txt.split())==tree(g),i)
                    need(f'check 2000000 ({g[0][0]}) ({g[-1][1]}) range{i} = true'in s,i)
            if n=='OldFineGrid':
                m=s.split('Conflict (')[1].split(':=')[1].split('\n\n')[0]
                need([int(t)for t in re.findall('-?[0-9]+',m)]==sum(es,[]),n)
            print('Source',f.name,sha(f),flush=True)
        expect=ledger['names']+([]if lang=='lean'else ledger['extraRocq'])
        need(set(names)==set(expect)and len(names)==len(expect),(lang,set(names)^set(expect)))
        keys[lang]=names
    print('PASS paired inventory, inputs, 1175 strip leaves, 14 proof trees, 7 conflict pairs. Compare theorem meanings separately.',flush=True)
    return keys

def imports():
    base=Path(os.environ['PEAR_MATHLIB']).resolve()
    libs=[]
    for name,pin in read(here/'mathlib.json').items():
        p=base if name=='mathlib'else base.parent/name
        got=subprocess.check_output(['git','-C',p,'rev-parse','HEAD'],text=True).strip()
        loc=p/'.lake/build/lib/lean'
        need(pin==got and loc.is_dir(),(name,pin))
        print('Pinned',name,pin)
        libs.append(str(loc))
    return libs

def variants(lean):
    return [
      ('FineGrid','1688103492','1688103493','switch_law'),
      ('Lens','1688103492','1688120941','adjacent_law'),
      ('CommonCell','wall (l+2) - wall l = 2/2000000'if lean else'wall h-wall l<=2/2000000',
         'wall (l+2) - wall l = 1/2000000'if lean else'wall h-wall l<=1/2000000','step_law'),
      ('OneMotion','<2/2000000','<1/2000000','distance_law'),
      ('Price','7 ≤ total p'if lean else'7<=total p','8 ≤ total p'if lean else'8<=total p','seven_law'),
      ('Price','total (choose a b) = 7'if lean else'total (choose a b)=7','total (choose a b) = 6'if lean else'total (choose a b)=6','choose_law'),
      ('Price','1689405784 = b'if lean else'1689405784=b','1689405784 = a'if lean else'1689405784=a','choose_law')]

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
                s=(path/('Old'+n+ext)).read_text()
                need(old in s,(n,old))
                bad=s.replace(old,new,-1 if n=='Lens'else 1)
                (path/('Test'+ext)).write_text(bad)
                err=build('Test',True)
                loc=int(re.search(r'Test\.lean:(\d+):'if lean else r'Test\.v", line (\d+),',err)[1])
                hit=[v.split()[1]for v in bad.splitlines()[:loc]if v.startswith(('theorem ','Theorem '))]
                need(hit and hit[-1]==target,(n,loc,err[:208]))
                print('REJECT',lang,n,old,'->',new,'at',target,loc,flush=True)
        if lean:
            (path/'Inspection.lean').write_text('import OldPrice\n'+''.join('#print axioms '+k+'\n'for k in keys))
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
                    need(found and found<=allowed and not key.startswith(('OldLens.','OldGridOrder.','OldFence.','OldFineGrid.')),(key,found))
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
