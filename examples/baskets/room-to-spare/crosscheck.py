"""Compare the integer observations with both trial files, then check their proofs."""
import csv,re,shutil,os,subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import ROOT,LEAN,ROCQ,run,digest,require,common

def data():
    with (ROOT/'examples/70-32.csv').open(newline='') as f:
        rows=list(csv.reader(f))
    require(rows[0]==['x','y','left','right'] and len(rows)==63,'header or count')
    xs=[tuple(map(int,row)) for row in rows[1:]]
    require(len(set((x,y) for x,y,i,j in xs))==len(xs),'duplicate coordinate')
    require(all(len(set(v))==len(xs) and all(0<=i<377 for i in v)
                for v in zip(*[row[2:] for row in xs])),'site reuse')
    return xs

ORDER=[2,0,1,3,4,6,8,9,10,11,12,13,15,16,17,18,19,20,21,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,7,48,49,50,51,52,14,23,28,53,54,55,5,56,57,58,59,60,61]
def validate(xs):
    require(len(xs)==62 and sorted(ORDER)==list(range(len(xs))),'permutation')
    xs=[xs[i] for i in ORDER]
    def z(x):return str(x)+'%Z' if x>=0 else '('+str(x)+')%Z'
    l='def report : Field := ['+','.join(f'({x},{y})' for x,y,*_ in xs)+']'
    r='Definition report : Field := ['+';'.join(f'({z(x)},{z(y)})' for x,y,*_ in xs)+'].'
    for f,line in (('BentTrial.lean',l),('BentTrial.v',r)):
        s=(ROOT/('lean' if f.endswith('lean') else 'rocq')/'pinned'/f).read_text()
        require(s.splitlines().count(line)==1,'different positions '+f)
        require(not re.search(r'\b(sorry|admit|Admit|Admitted|axiom|Axiom|unsafe|native_decide|native_compute|extern|Abort|implemented_by)\b',s),f)
    for f in ['ThreeCorners.lean','ThreeCorners.v']:
        s=(ROOT/'examples'/f).read_text()
        require(not re.search(r'\b(sorry|admit|Admit|Admitted|axiom|Axiom|unsafe|native_decide|native_compute|extern|Abort|implemented_by)\b',s),f)
    return re.findall(r'^theorem (\w+)',(ROOT/'examples/ThreeCorners.lean').read_text(),re.M)

def later(d,*args,stream=subprocess.PIPE):
    p=subprocess.run(args,cwd=d,env=dict(os.environ,LEAN_PATH=str(d)),stdout=stream,
                     stderr=subprocess.PIPE,timeout=360)
    out=((p.stdout or b'')+p.stderr).decode(errors='replace')
    require(p.returncode==0 and not re.search('warning:|sorryAx|admitted',out,re.I),(args,out[-800:]))
    return out

def replay(d,names,second=True):
    for f in [ROOT/'lean/pinned/SunflowerGaps.lean',ROOT/'rocq/pinned/SunflowerGaps.v',ROOT/'lean/pinned/OneBend.lean',ROOT/'rocq/pinned/OneBend.v',ROOT/'lean/pinned/BentTrial.lean',ROOT/'rocq/pinned/BentTrial.v',ROOT/'lean/pinned/GentleTurn.lean',ROOT/'rocq/pinned/GentleTurn.v',LEAN,ROCQ,ROOT/'lean/lean-toolchain',ROOT/'examples/ThreeCorners.lean',ROOT/'examples/ThreeCorners.v']:
        shutil.copyfile(f,d/f.name)
    for m in ['SunflowerGaps','OneBend','BentTrial','GentleTurn','Clearance','ThreeCorners']:
        run(d,'rocq','c','-q',m+'.v')
    decls=re.findall(r'^(?:Lemma|Theorem) (\w+)',(d/'ThreeCorners.v').read_text(),re.M)
    require(len(decls)==len(set(decls))==6,'Rocq declaration count')
    (d/'Check.v').write_text('Require ThreeCorners.\n'+''.join('Print Assumptions ThreeCorners.'+n+'.\n' for n in decls))
    result=run(d,'rocq','c','-q','Check.v')
    require(result.count('Closed under the global context')==len(decls) and 'Axioms:' not in result,result)
    run(d,'rocqchk','-silent','ThreeCorners')
    print('PASS Rocq closed claims and rocqchk including the data',len(decls),flush=True)
    for m in ['SunflowerGaps','OneBend','BentTrial','GentleTurn','Clearance','ThreeCorners']:
        later(d,'lean','-j2','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
    q=['ThreeCorners.'+n for n in names]
    (d/'Check.lean').write_text('import ThreeCorners\n'+''.join('#print axioms '+n+'\n' for n in q))
    output=run(d,'lean','-j2','-DwarningAsError=true','Check.lean').strip().splitlines()
    require(len(output)==len(q),'audit size')
    for line,n in zip(output,q,strict=True):
        a=re.fullmatch("'"+n+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",line)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),line)
        print(line)
    nd=d/'Exact.ndjson'
    with nd.open('xb') as stream:run(d,'leanexport','ThreeCorners','--',*q,stream=stream)
    h=digest(nd)
    print('PASS fresh Lean trial and axiom inventory. Export',h,flush=True)
    require('Lean default kernel accepts' in later(d,'leanchecker','--from-export',str(nd)),'Lean checker')
    print('PASS Lean default kernel replay',flush=True)
    if second:
        report=later(d,'lean4lean','-v','--import',str(nd))
        added={l.split('adding thmDecl ',1)[1].split()[0] for l in report.splitlines() if 'adding thmDecl ' in l}
        require(set(q)<=added and h==digest(nd),'second reader inventory')
        print('PASS lean4lean on the same export',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--dual',action='store_true')
    args=parser.parse_args()
    common()
    xs=data()
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','prior CSV')
    names=validate(xs)
    require(len(names)==len(set(names))==3 and names==re.findall(r'^Theorem (\w+)',(ROOT/'examples/ThreeCorners.v').read_text(),re.M),'claim names')
    print('PASS same 62 positions, with proof order a permutation of the unchanged CSV',digest(ROOT/'examples/70-32.csv'),flush=True)
    for bad in [xs[:-1],[(x+int(j==0),y,k,t) for j,(x,y,k,t) in enumerate(xs)],xs[::-1]]:
        try:validate(bad)
        except ValueError:continue
        raise ValueError('missing drift rejection')
    print('PASS truncation, one-coordinate edit and reordering rejected.',flush=True)
    with TemporaryDirectory() as td:replay(Path(td),names,args.dual)
    print('PASS forced slope, three signed corner contacts and an exact example.')
