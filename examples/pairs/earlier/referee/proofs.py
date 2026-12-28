"""Small replay for typed common declarations. Run in a basket or give the directory.
A shared sentence still requires a comparison of the two vocabularies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,sys,os,re,subprocess,shutil,json
if not __debug__:raise RuntimeError('Use assertions')
root=Path(__file__).resolve().parent
kit=(root/sys.argv[1]).resolve() if len(sys.argv)>1 else root
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd,stream=None,bad=None):
    p=subprocess.run(cmd,cwd=work,env=dict(os.environ,LEAN_PATH=str(work)+libs,LEAN_NUM_THREADS='2',
        TMPDIR=str(work)),stdout=stream if stream is not None else subprocess.PIPE,stderr=subprocess.PIPE,timeout=540 if libs else 150)
    msg=((p.stdout or b'')+p.stderr).decode('utf8','replace')
    if bad:
        line,pattern=bad
        hit=re.search(pattern,msg)
        if not p.returncode or not hit or int(hit[1])<line or 'Error' not in msg and 'error' not in msg:
            raise RuntimeError('Expected proof rejection '+str(cmd)+'\n'+msg[:470])
        return hit[1]
    if p.returncode or re.search(r'warning:|\bsorryAx\b|\badmitted\b',msg,re.I):
        raise RuntimeError(str(cmd)+'\n'+msg[:640]+'\n'+msg[-370:])
    return msg
def text(p):return p.read_text(encoding='utf8')
spec=json.loads((kit/'laws.json').read_bytes())
name=spec['module']
assert name.isidentifier()
libs=''
if spec.get('mathlib'):
    assert name=='Millimetres'
    paths=[Path(t).resolve()for t in os.environ.get('LEAN_PATH','').split(os.pathsep)if t and Path(t).is_dir()]
    lib=next((p for p in paths if (p/'Mathlib/Tactic.olean').exists()),None)
    assert lib is not None,'Supply compiled Mathlib. See MAP.md.'
    rev=subprocess.check_output(['git','-C',str(lib.parents[3]),'rev-parse','HEAD'],text=True,env=dict(os.environ,GIT_OPTIONAL_LOCKS='0',GIT_NO_LAZY_FETCH='1')).strip()
    assert rev==spec['mathlib']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    libs=os.pathsep+os.pathsep.join(map(str,paths))
    print('Compiled Mathlib',rev)
terms=kit/'common'/(name+'.terms')
items=re.findall(r'^@@ (\w+) : ([^\n]+)\n(.*?)(?=^@@ |\Z)',text(terms),re.S|re.M)
laws=[k for k,t,v in items if k.endswith('Law')]
assert len(items)==text(terms).count('@@ ')==len({k for k,t,v in items}) and laws
assert all(t=='Prop' for k,t,v in items if k in laws)
roots=[re.sub('([a-z0-9])([A-Z])',r'\1_\2',k).lower() for k in laws]
def check(side,suffix):
    islean=side=='lean'
    cmd=['lean','-j2','-DwarningAsError=true'] if islean else ['rocq','c','-q']
    for n in [*spec.get('sources',{}).get(side,spec.get('support',[])),name]:
        p=kit/side/(n+suffix)
        data=text(p)
        # Queries for the axiom report are not declarations. Compile the exact bytes.
        inspected=re.sub(r'(?m)^#print axioms [a-zA-Z0-9_.]+[ \t]*$','',data) if islean else data
        if islean and n=='NaturesVeto':
            assert digest(p)=='c5e236a77a252342b7af3c37d0ab8fca094fa3fb526643a633e5f78052c463ca'
            for comment in ['/-- Release only if safe is possible and unsafe is excluded. On an',
                            '/-- Any rule that never releases an unsafe model releases only where']:
                assert inspected.splitlines().count(comment)==1
                inspected=inspected.replace(comment,comment.replace('unsafe','negative'))
        assert not re.search(r'\b(Admit|Admitted|admit|sorry|axiom|axioms|Axiom|Axioms|Parameter|Parameters|unsafe|native_decide|implemented_by|extern|Abort|native_compute)\b',inspected),p
        dst=work/(n+suffix)
        dst.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(p,dst)
        print('Source',n+suffix,digest(p))
        flags=['-Dlinter.deprecated=false'] if islean and n in ('CherryPicker','MissingPeach/Observation','MissingPeach/Lists') else []
        run([*cmd,*flags,*(['-o',n+'.olean'] if islean else []),n+suffix])
    for k,t,v in items:
        ty=t if islean else t.replace('Nat','nat').replace('Bool','bool').replace('List','list').replace('→','->')
        line=('def ' if islean else 'Definition ')+k+' : '+ty+' :=\n'+v.rstrip()+('' if islean else '\n.')
        assert ('\n'+data+'\n').count('\n'+line+'\n')==1,k
    for k,r in zip(laws,roots):
        d=f'theorem {r} : {k} := by' if islean else f'Theorem {r} : {k}.'
        assert data.splitlines().count(d)==1,d
    targets=[name+'.'+r for r in roots]+spec.get('also',{}).get(side,[])
    audit=work/('Inspect'+suffix)
    if islean:
        audit.write_text('import '+name+'\n'+''.join('#print axioms '+n+'\n' for n in targets))
        res=run([*cmd,'-o','Inspect.olean',audit.name]).strip().splitlines()
        assert len(res)==len(targets),res
        for n,row in zip(targets,res):
            m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
            assert m and n==m[1] and (not m[2] or set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}),row
            print(row)
        src=work/'proof.ndjson'
        with src.open('xb') as f:run(['leanexport','Inspect','--',*targets],stream=f)
        h=digest(src)
        assert 'Lean default kernel accepts' in run(['leanchecker','--from-export',src.name]) and digest(src)==h
        out=run(['lean4lean','-v','--import',src.name])
        assert set(targets)<={s.split()[2]for s in out.splitlines()if s.startswith('adding thmDecl ')}
        assert digest(src)==h
        print('PASS leanchecker and lean4lean on same export',h,*targets,flush=True)
    else:
        audit.write_text('Require '+name+'.\n'+''.join('Print Assumptions '+n+'.\n'for n in targets))
        res=run([*cmd,audit.name]).strip().splitlines()
        if name=='Millimetres':
            # Standard Rocq real-number dependencies for this module only.
            signature="Axioms: ClassicalDedekindReals.sig_forall_dec : forall P : nat -> Prop, (forall n : nat, {P n} + {~ P n}) -> {n : nat | ~ P n} + {forall n : nat, P n} FunctionalExtensionality.functional_extensionality_dep : forall (A : Type) (B : A -> Type) (f g : forall x : A, B x), (forall x : A, f x = g x) -> f = g"
            assert ' '.join(' '.join(res).split())==' '.join([signature]*len(targets)),res
            print('All named Rocq real proofs use',signature)
        else:assert res==['Closed under the global context']*len(targets),res
        run(['rocqchk','-bytecode-compiler','yes','-silent',name])
        print('PASS recursive rocqchk, recorded real assumptions' if name=='Millimetres' else 'PASS recursive rocqchk, closed',*targets,flush=True)
    for label,old,new in spec['changes']:
        assert text(terms).count(old)==1 and data.count(old)==1
        file=work/('Alter'+suffix)
        file.write_text(data.replace(old,new),encoding='utf8')
        first=min(i+1 for i,s in enumerate(data.splitlines()) if s.startswith(('theorem ','private theorem ','Theorem ','Lemma ')))
        pattern=re.escape(file.name)+(r':(\d+):\d+: error' if islean else r'", line (\d+),')
        at=run([*cmd,file.name],bad=(first,pattern))
        print('REJECT',p.name,label,'at proof line',at,flush=True)

print('Reader',digest(Path(__file__)),'spec',digest(kit/'laws.json'))
print('Common text',digest(terms),len(items),'declarations',len(laws),'laws')
for side,suffix in [('lean','.lean'),('rocq','.v')]:
    with TemporaryDirectory(prefix='orchard-b-') as tmp:
        work=Path(tmp)
        print(run([side,'--version']).splitlines()[0])
        check(side,suffix)
print('PASS',name,'both proof routes, same typed bodies and',2*len(spec['changes']),'rejections')
