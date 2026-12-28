"""Use the original pinned Review 18 module and the supplied Lean 4.32.1 Mathlib environment."""
from pathlib import Path
import os,sys,re,json,subprocess,hashlib,argparse,tempfile
here=Path(__file__).resolve().parent
def need(q,x):
    if not q:raise ValueError(x)
def digest(body):return hashlib.sha256(body).hexdigest()
def clean(p):return p.read_bytes().replace(b'\r\n',b'\n')
def run():
    arg=argparse.ArgumentParser()
    arg.add_argument('--gold',type=Path,required=True)
    arg.add_argument('--lean',type=Path,required=True)
    arg.add_argument('--mathlib',type=Path,required=True)
    a=arg.parse_args();pin=json.loads((here/'sources.json').read_bytes())
    original=clean(a.gold);need(digest(original)==pin['inputs']['proofs/GoldenResidual.lean'],'wrong GOLD version')
    binary=a.lean.resolve();math=a.mathlib.resolve()
    version=subprocess.check_output([str(binary),'--version'],text=True).strip()
    need('version 4.32.1,'in version,version);print(version,flush=True)
    head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=math,text=True).strip()
    need(head==pin['mathlib'],head);print('Mathlib checkout',head)
    checker=binary.with_name('leanchecker'+binary.suffix)
    for f in [binary,checker,math/'lake-manifest.json']:
        print('Local',f.name,digest(f.read_bytes()))
    libs=[str(math/'.lake/build/lib/lean')]+[str(p)for p in sorted(math.parent.glob('*/.lake/build/lib/lean'))if p.parents[3]!=math]
    with tempfile.TemporaryDirectory()as t:
        tmp=Path(t);env=dict(os.environ,LEAN_PATH=os.pathsep.join([t]+libs),LEAN_NUM_THREADS='2')
        def call(*cmd,fail=False):
            p=subprocess.run(list(map(str,cmd)),env=env,cwd=tmp,capture_output=True,timeout=270)
            s=(p.stdout+p.stderr).decode('utf8','replace').replace('\r','')
            if fail:need(p.returncode>0 and 'type mismatch'in s.lower()and 'unknown identifier'not in s,s[:500])
            else:need(p.returncode==0 and not re.search('warning|sorryAx',s,re.I),s[:700])
            return s
        def build(key,body,names):
            (tmp/(key+'.lean')).write_bytes(body)
            out=call(binary,'-j2','--trust=0','-DwarningAsError=true','-o',key+'.olean',key+'.lean')
            hits=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])",out)
            need([x for x,y in hits]==names,key)
            for x,y in hits:need(not y or set(y.split(', '))<={'propext','Classical.choice','Quot.sound'},x)
            print('PASS',key,digest(body),len(hits),'named reports',flush=True)
            for x,y in hits:print(x,y or 'none')
            s=call(checker,'--verbose',key)
            need(len(s)>0,'empty replay')
            print('PASS leanchecker',key,len(s),'characters',flush=True)
        build('GoldenResidual',original,['Review18.Gold.'+n for n in re.findall('^#print axioms (\\w+)',original.decode(),re.M)])
        build('Dial',clean(here/'lean/Dial.lean'),[])
        src=clean(here/'Link.lean').decode()
        names=['GoldLink.'+n for n in re.findall('^theorem (\\w+)',src,re.M)]
        need(len(names)==6,names)
        build('Link',(src+''.join('#print axioms '+n+'\n'for n in names)).encode(),names)
        bad='import Link\nexample (n m : Nat) : (Review18.Gold.axis Review18.Gold.beta n % 6, ⌊(m:ℝ)*GoldLink.residual n+1/2⌋)=Dial.display (m+1) n := GoldLink.instrument n m\n'
        (tmp/'Wrong.lean').write_text(bad,encoding='utf8')
        call(binary,'-j1','--trust=0','Wrong.lean',fail=True)
        print('REJECT scale edit. PASS new instrument theorem against the original GOLD definitions.')
if __name__=='__main__':run()
