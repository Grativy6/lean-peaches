"""The real bridge, schedule and global minimum. For the integer checks see kernel.py."""
from kernel import ROOT,PARTS,source,digest,require
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,re,shutil,subprocess,os,json

REAL={
  "ArcBox": [
    "shapes_law",
    "vertex_law",
    "lift_law",
    "ordered_law",
    "range_law",
    "crossing_law",
    "path_law",
    "mimic_law"
  ],
  "EverySquare": [
    "expansion_law",
    "positive_law",
    "interior_law",
    "parent_law",
    "digit_law",
    "one_rival_law",
    "any_schedule_law"
  ],
  "SevenExactly": [
    "counterpart_law",
    "scale_law",
    "rivals_law",
    "lower_law",
    "each_law",
    "positive_law",
    "calibrated_law",
    "upper_law",
    "minimum_law"
  ]
}
PRIOR=['Guard','Reports','Precision','TwoDials','OneEllipse','Sweep','BandCases','DialSets','OneCorner']
KEYS=[k+'.'+v for k in REAL for v in REAL[k]]
ALL=[k+'.'+v for k in PARTS for v in PARTS[k]]+KEYS
CLOSED='ArcBox.shapes_law'
IVT={'ArcBox.mimic_law','EverySquare.digit_law','EverySquare.one_rival_law','EverySquare.any_schedule_law',
     'SevenExactly.rivals_law','SevenExactly.lower_law','SevenExactly.minimum_law'}

def paths():
    # A built Mathlib checkout and its Lake siblings are sufficient. No download.
    pins=json.loads((ROOT/'common/mathlib.json').read_text())
    path=Path(os.environ.get('PEAR_MATHLIB',ROOT/'.lake/packages/mathlib')).resolve()
    require(path.is_dir(),'Set PEAR_MATHLIB to the pinned Mathlib checkout. See README.md.')
    folders=[]
    for key,revision in pins.items():
        p=path if key=='mathlib' else path.parent/key
        got=subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
        require(got==revision,(key,got,revision))
        folder=p/'.lake/build/lib/lean'
        require(folder.is_dir(),key+' must be built')
        folders.append(str(folder))
        print('Git revision',key,got)
    return folders

def common():
    lines=(ROOT/'common/EverySquare.terms').read_text().splitlines()
    require(lines[1::2]==ALL and len(set(ALL))==41 and len(lines)==82,'combined inventory')
    pins=(ROOT/'common/parents.sha256').read_text().splitlines()
    require(len(pins)==18,'parent files')
    for row in pins:
        h,name=row.split()
        require(digest(ROOT/name)==h,name)
    print('PASS pinned local dependency files',len(pins))
    for lang in ['lean','rocq']:
        for k in REAL:
            f=source(lang,k)
            code=f.read_text()
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',code,re.I),k)
            require(re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',code)==REAL[k],k)
            print('Source',f.name,digest(f))
        for k,count in [('Strips',10),('Vertex',1),('ArcBox',4),('EverySquare',11)]:
            specs=(ROOT/'common'/(k+'.defs')).read_text().split('@@ ')[1:]
            require(len(specs)==count,k)
            code=source(lang,k).read_text()
            for spec in specs:
                header,body=spec.rstrip().split('\n',1)
                if lang=='rocq':
                    header=header.replace('Bool','bool')
                    if k=='ArcBox' and header.startswith('wall '):
                        body=body.replace('i+1)','i+1)%Z').replace('2*k)','2*k)%Z')
                    if k=='ArcBox' and header.split()[0] in ['disc','det']:
                        body='  ('+body[2:]+')%Z'
                text=('def ' if lang=='lean' else 'Definition ')+header+' :=\n'+body+('\n' if lang=='lean' else '.\n')
                require(code.count(text)==1,(lang,k,header))
    print('PASS combined inventory of 41 names and 26 definitions. Compare the written hypotheses too.')

def check(mode,dual=True):
    with TemporaryDirectory() as t:
        d=Path(t)
        lean=mode=='lean'
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+(paths() if lean else [])))
        def run(*cmd,stream=subprocess.PIPE):
            r=subprocess.run(cmd,cwd=d,env=env,stdout=stream,stderr=subprocess.PIPE,timeout=3500)
            text=((r.stdout or b'')+r.stderr).decode('utf8','replace')
            require(r.returncode==0 and not re.search(r'warning[: ]|\badmitted\b|sorryAx',text,re.I),
                    (cmd,text[:500],text[-440:]))
            return text
        if lean:shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        version=run('lean' if lean else 'rocq','--version').strip()
        require(('4.37.0-rc1' if lean else '9.3.1') in version,version)
        print(version)
        for k in PRIOR+list(PARTS)+list(REAL):
            p=ROOT/'inherited'/(k+('.lean' if lean else '.v')) if k in PRIOR else source(mode,k)
            shutil.copyfile(p,d/p.name)
            if lean:run('lean','-j2','-DwarningAsError=true','-o',k+'.olean',p.name)
            else:run('rocq','c','-q',p.name)
        if lean:
            (d/'RealAudit.lean').write_text('import SevenExactly\n'+''.join('#print axioms '+x+'\n'for x in KEYS))
            info=run('lean','-o','RealAudit.olean','RealAudit.lean').strip().splitlines()
            require(len(info)==len(KEYS),'Lean audit')
            for key,row in zip(KEYS,info):
                print(row)
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
                require(m and m[1]==key and set(m[2].split(', ') if m[2] else [])<=
                        {'propext','Classical.choice','Quot.sound'},key)
            if dual:
                dest=d/'terms.ndjson'
                with dest.open('xb') as f:run('leanexport','RealAudit','--',*KEYS,stream=f)
                h=digest(dest)
                require('Lean default kernel accepts' in run('leanchecker','--from-export',str(dest)),'kernel')
                msg=run('lean4lean','-v','--import',str(dest))
                added={l.split('adding thmDecl ',1)[1].split()[0] for l in msg.splitlines() if 'adding thmDecl ' in l}
                require(set(KEYS)<=added and h==digest(dest),'second reader')
                print('PASS both Lean readers on the same real export',h)
        else:
            (d/'RealAudit.v').write_text('Require ArcBox EverySquare SevenExactly.\n'+''.join(
                'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in KEYS))
            info=run('rocq','c','-q','RealAudit.v').split('CHECK ')[1:]
            require(len(info)==len(KEYS),'Rocq audit')
            for key,r in zip(KEYS,info):
                name,body=r.split('\n',1)
                require(key==name.strip(),key)
                print(key,body.strip())
                if key==CLOSED:require(body.strip()=='Closed under the global context',key)
                else:
                    allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
                    if key in IVT:allowed.add('ClassicalDedekindReals.sig_not_dec')
                    require(set(re.findall(r'(?m)^([\w.]+)\s*:',body.split('Axioms:',1)[1]))==allowed,key)
            if dual:
                run('rocqchk','-silent','SevenExactly')
                print('PASS rocqchk including the real geometry and grid dependencies.')
        print('PASS',mode,'all',len(KEYS),'real-layer results including SevenExactly.minimum_law')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=['lean','rocq','contract'])
    p.add_argument('--compile-only',action='store_true',help='Compile and inspect assumptions, skipping extra kernel replays.')
    a=p.parse_args()
    common()
    for mode in ['lean','rocq']:
        if a.only in (None,mode):check(mode,not a.compile_only)
