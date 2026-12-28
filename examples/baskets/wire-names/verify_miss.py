"""Replay wire identification using B94's unchanged mask definitions and no Mathlib."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,os,subprocess,shutil,re,json,hashlib
here=Path(__file__).resolve().parent;kit=here.parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def need(c,t):
    if not c:raise ValueError(t)
ledger=read(here/'inventory.json')
prior=ledger['prior']
modules=prior+ledger['modules']+['FirstMiss']
def common():
    need(len(set(ledger['names']))==len(ledger['names'])==32,'ledger')
    keys={}
    for file,expected in ledger['source94'].items():
        need(sha(kit/'fifty-two'/file)==expected,file)
        print('B94',file,expected)
    for lang,ext in [('lean','.lean'),('rocq','.v')]:
        names=[]
        for n in ledger['modules']:
            f=here/lang/(n+ext);s=f.read_text(encoding='utf8')
            need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',s,re.I),f.name)
            names.extend(n+'.'+k for k in re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',s))
            print('Source',f.name,sha(f),flush=True)
        expected=ledger['names']+([]if lang=='lean'else ledger['extraRocq'])
        need(set(names)==set(expected)and len(names)==len(expected),lang)
        keys[lang]=names
    print('PASS matched names plus seven Rocq helpers. Inspect the hypotheses separately.')
    extra=['FirstMiss.sample_law','FirstMiss.check_law','FirstMiss.exact_law','FirstMiss.omitted_law']
    for lang,ext in [('lean','.lean'),('rocq','.v')]:
        f=here/'challenge'/lang/('FirstMiss'+ext)
        s=f.read_text(encoding='utf8')
        need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',s,re.I),f.name)
        need(['FirstMiss.'+k for k in re.findall(r'(?m)^(?:theorem|Theorem) (\w+)',s)]==extra,lang)
        print('Source',f.name,sha(f))
    return dict(lean=extra,rocq=extra)
def variants(lean):
    return [
        ('FirstMiss','3,1,2,0,4'if lean else'3;1;2;0;4','1,3,2,0,4'if lean else'1;3;2;0;4','check_law'),
        ('FirstMiss','getD 5)=2'if lean else'[0;2;3])=2','getD 5)=3'if lean else'[0;2;3])=3','omitted_law')]
def replay(lang,keys,control=False):
    lean=lang=='lean'
    ext='.lean' if lean else '.v'
    libs=[]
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
            shutil.copyfile((kit/'fifty-two'if n in prior else here/'challenge' if n=='FirstMiss' else here)/lang/(n+ext),path/(n+ext))
            print('Building',n,flush=True)
            build(n)
        if control:
            for n,old,new,target in variants(lean):
                s=(path/(n+ext)).read_text()
                need(old in s,(n,old))
                bad=s.replace(old,new,1)
                (path/('Test'+ext)).write_text(bad)
                err=build('Test',True)
                loc=int(re.search(r'Test\.lean:(\d+):'if lean else r'Test\.v", line (\d+),',err)[1])
                hit=[v.split()[1].split(':')[0]for v in bad.splitlines()[:loc]if v.startswith(('theorem ','Theorem ','Lemma '))]
                need(hit and hit[-1]==target,(n,loc,err[:208]))
                print('REJECT',lang,n,old,'->',new,'at',target,loc,flush=True)
        if lean:
            (path/'Inspection.lean').write_text('import FirstMiss\n'+''.join('#print axioms '+k+'\n'for k in keys))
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
            for key,r in zip(keys,lines,strict=True):
                name,report=r.split('\n',1)
                need(key==name.strip(),key)
                need(report.strip()=='Closed under the global context',key)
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
