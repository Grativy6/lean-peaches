"""Which tenths transitions decide the type? See kernel.py for the ring identities."""
from kernel import ROOT,PARTS,source,digest,require
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,re,shutil,subprocess,os,json

REAL={
  "Cap": [
    "bend_law",
    "project_law",
    "shape_law",
    "move_law",
    "transfer_law"
  ],
  "BandTable": [
    "anchors_law",
    "bounds_law",
    "pass_law"
  ],
  "SwapY": [
    "align_law",
    "lower_law",
    "common_law",
    "omit9_law",
    "omit11_law",
    "omit13_law",
    "omit15_law"
  ],
  "FourRivals": [
    "cells_law",
    "altXWindows_law",
    "altXMatches_law",
    "omit9Windows_law",
    "omit9Matches_law",
    "omit11Windows_law",
    "omit11Matches_law",
    "omit13Windows_law",
    "omit13Matches_law",
    "omit15Windows_law",
    "omit15Matches_law"
  ],
  "TileChoice": [
    "enough_law",
    "gap_law",
    "sorted_law"
  ],
  "AllFour": [
    "all_law",
    "places_law",
    "horizontal_law",
    "vertical_law",
    "classify_law"
  ]
}
KEYS=[k+'.'+v for k in REAL for v in REAL[k]]
ALL=[k+'.'+v for k in PARTS for v in PARTS[k]]+KEYS

IVT={'SwapY.lower_law','FourRivals.altXMatches_law','FourRivals.omit9Matches_law','FourRivals.omit11Matches_law','FourRivals.omit13Matches_law','FourRivals.omit15Matches_law','AllFour.places_law','AllFour.horizontal_law','AllFour.vertical_law','AllFour.classify_law'}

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
    pins=(ROOT/'common/B91.sha256').read_text().splitlines()
    require(len(pins)==33,'pin count')
    for line in pins:
        h,src=line.split()
        require(digest(ROOT/src)==h,src)
    lines=(ROOT/'common/AllFour.terms').read_text().splitlines()
    require(lines[1::2]==ALL and len(set(ALL))==39 and len(lines)==78,'combined inventory')
    for lang in ['lean','rocq']:
        for k in REAL:
            f=source(lang,k)
            code=f.read_text()
            require(not re.search(r'\b(sorry|admit|admitted|axioms?|unsafe|implemented_by|extern|native_decide|native_compute|abort|parameters?)\b',code,re.I),k)
            require(re.findall(r'(?m)^(?:theorem|Theorem|Lemma) (\w+)',code)==REAL[k],k)
            print('Source',f.name,digest(f))
        for k,count in [('BowForm',4),('Cap',2),('SwapY',6)]:
            specs=(ROOT/'common'/(k+'.defs')).read_text().split('@@ ')[1:]
            require(len(specs)==count,k)
            code=source(lang,k).read_text()
            for spec in specs:
                header,body=spec.rstrip().split('\n',1)
                if lang=='rocq':
                    header=header.replace('Bool','bool')
                text=('def ' if lang=='lean' else 'Definition ')+header+' :=\n'+body+('\n' if lang=='lean' else '.\n')
                require(code.count(text)==1,(lang,k,header))
    print('PASS combined inventory of 39 names and 12 definitions. Compare the written hypotheses too.')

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
        for k in ["ClockAlgebra","ClockRank","Crossings","ImageForm","FourSigns","ConicClock","WallTimes","TimeBoxes","ClockFaces","ThreeKnots","FourY","ThreeX","Secants","Parabola","FewValues","PickEvents"]+list(PARTS)+list(REAL):
            p=source(mode,k)
            shutil.copyfile(p,d/p.name)
            if lean:run('lean','-j2','-DwarningAsError=true','-o',k+'.olean',p.name)
            else:run('rocq','c','-q',p.name)
        if lean:
            (d/'RealAudit.lean').write_text('import AllFour\n'+''.join('#print axioms '+x+'\n'for x in KEYS))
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
            (d/'RealAudit.v').write_text('Require Cap BandTable SwapY FourRivals TileChoice AllFour.\n'+''.join(
                'Goal True. Proof. idtac "CHECK '+k+'". exact I. Qed.\nPrint Assumptions '+k+'.\n' for k in KEYS))
            info=run('rocq','c','-q','RealAudit.v').split('CHECK ')[1:]
            require(len(info)==len(KEYS),'Rocq audit')
            for key,r in zip(KEYS,info):
                name,body=r.split('\n',1)
                require(key==name.strip(),key)
                print(key,body.strip())
                allowed={'ClassicalDedekindReals.sig_forall_dec','FunctionalExtensionality.functional_extensionality_dep'}
                if key=='AllFour.all_law':allowed.remove('FunctionalExtensionality.functional_extensionality_dep')
                if key in {'AllFour.horizontal_law','AllFour.vertical_law','AllFour.classify_law'}:
                    allowed.add('Classical_Prop.classic')
                if key=='FourRivals.cells_law':
                    require(body.strip()=='Closed under the global context',key)
                    continue
                if key in IVT:allowed.add('ClassicalDedekindReals.sig_not_dec')
                require(set(re.findall(r'(?m)^([\w.]+)\s*:',body.split('Axioms:',1)[1]))==allowed,key)
            if dual:
                run('rocqchk','-silent','AllFour')
                print('PASS rocqchk including all event classification results.')
        print('PASS',mode,'all',len(KEYS),'real-layer results including AllFour.classify_law')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--only',choices=['lean','rocq','contract'])
    p.add_argument('--compile-only',action='store_true',help='Compile and inspect assumptions, skipping extra kernel replays.')
    a=p.parse_args()
    common()
    for mode in ['lean','rocq']:
        if a.only in (None,mode):check(mode,not a.compile_only)
