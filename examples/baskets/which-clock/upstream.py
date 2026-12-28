"""Check the postprocessing theorem against the same pinned dependencies as Delivered."""
from shared import *
import verify
import os,re,subprocess,shutil
from tempfile import TemporaryDirectory
names=['Upstream.'+k+'_law'for k in ['joint','source','reversible','one_source','full_cost']]
modules=verify.modules+['Upstream']
def variants(lean):
    return [('Upstream','then 17 else 13','then 16 else 13','full_cost_law'),
            ('Upstream','Reliable encode n 1 1','Reliable encode n 1 0','one_source_law')]
def replay(lang,keys,control=False):
    lean=lang=='lean'
    ext='.lean' if lean else '.v'
    libs=verify.imports() if lean else []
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
            shutil.copyfile((kit/'one-faded'if n in verify.prior else here/'origin'if n=='Upstream'else here)/lang/(n+ext),path/(n+ext))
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
                hit=[v.split()[1]for v in bad.splitlines()[:loc]if v.startswith(('theorem ','Theorem '))]
                need(hit and hit[-1]==target,(n,loc,err[:208]))
                print('REJECT',lang,n,old,'->',new,'at',target,loc,flush=True)
        if lean:
            (path/'Inspection.lean').write_text('import Upstream\n'+''.join('#print axioms '+k+'\n'for k in keys))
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
            allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep','ClassicalDedekindReals.sig_not_dec','Classical_Prop.classic'}
            for key,r in zip(keys,lines,strict=True):
                name,report=r.split('\n',1)
                need(key==name.strip(),key)
                if 'Closed under the global context'in report:need(report.strip()=='Closed under the global context',key)
                else:
                    found=set(re.findall(r'(?m)^([\w.]+)\s*:',report.split('Axioms:',1)[1]))
                    need(found and found<=allowed and not key.startswith(('BadValue.',)),(key,found))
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
    verify.common()
    for lang,ext in [('lean','.lean'),('rocq','.v')]:
        f=here/'origin'/lang/('Upstream'+ext)
        s=f.read_text()
        need(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?|vm_cast_no_check)\b',s,re.I),f.name)
        need(['Upstream.'+k for k in re.findall(r'(?m)^(?:theorem|Theorem) (\w+)',s)]==names,f.name)
        print('Source',f.name,sha(f),flush=True)
        if args.only in (None,lang):replay(lang,names,args.mutate)
