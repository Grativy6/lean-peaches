"""Decide both shapes for one very small change of schedule."""
from data import ROOT,require,joint,readings,fit,R,BASE,PLAN
from verify import run,digest
import re,shutil,tempfile
from pathlib import Path

def slip():
    early=[R(i,1000)-(R(1,10**14) if i==444 else 0) for i in PLAN]
    pts=[joint(t) for t in early]
    represented=[tuple(round(x*BASE) for x in p) for p in pts]
    require(all(abs(x*BASE-y)*2<1 for p,q in zip(pts,represented) for x,y in zip(p,q)),'rounding boundary')
    changes=[(i,j,v-u) for i,(p,q) in enumerate(zip(readings(),represented))
                    for j,(u,v) in enumerate(zip(p,q)) if u!=v]
    require(changes==[(2,1,-1)],changes)
    return represented

def statements():
    def lit(z):return str(z) if z>=0 else '('+str(z)+')'
    def record(points):
        return ' '.join('('+str(x)+','+lit(y)+')' for x,y in points)
    measured=slip()
    for r,delta in [('open_fit',0),('closed_fit',8)]:
        witness=[(20*x+(-1)**i*delta,20*y-(-1)**i*delta) for i,(x,y) in enumerate(measured)]
        rank,coef=fit([tuple(map(R,q)) for q in witness])
        a,b,c,d,e,f=coef
        disc=b*b-4*a*c
        require(rank==5 and (disc>0 if delta==0 else disc<0),'wrong type')
        yield r,'Certified '+record(measured)+' '+record(witness)+' '+' '.join(map(lit,coef))+' '+('true' if delta==0 else 'false')

def replay():
    with tempfile.TemporaryDirectory() as path:
        t=Path(path)
        for language,ext in [('Lean','lean'),('Rocq','v')]:
            name='Early.'+ext
            src=ROOT/'examples'/name
            shutil.copyfile(src,t/name)
            s=src.read_text()
            require(not re.search(r'\b(sorry|axiom|admit|unsafe|native_decide|native_compute|abort|admitted|axioms?|parameter|extern)\b',s,re.I),'unreviewed '+name)
            terms=list(statements())
            for key,body in terms:
                prefix='theorem ' if ext=='lean' else 'Theorem '
                suffix=' := by' if ext=='lean' else '.'
                require(s.splitlines().count(prefix+key+' : '+body+suffix)==1,'input drift '+key)
            print('PASS',language,'literals rederived by Python',digest(src))
        keys=['Early.'+k for k,_ in terms]
        run(t,'lean','-DwarningAsError=true','-o','Early.olean','Early.lean')
        (t/'A.lean').write_text('import Early\n'+''.join('#print axioms '+k+'\n' for k in keys))
        info=run(t,'lean','A.lean').strip().splitlines()
        require(len(info)==len(keys),'Lean reports')
        for key,row in zip(keys,info):
            print(row)
            m=re.fullmatch("'"+key+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
            require(m and (not m[1] or set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'}),key)
        dest=t/'r.ndjson'
        with dest.open('xb') as stream:run(t,'leanexport','Early','--',*keys,stream=stream)
        sha=digest(dest)
        require('Lean default kernel accepts' in run(t,'leanchecker','--from-export',str(dest)),'kernel')
        l4l=run(t,'lean4lean','-v','--import',str(dest))
        require(sha==digest(dest) and all('adding thmDecl '+k in l4l for k in keys),'second proof reader')
        print('PASS two Lean readers',sha)
        run(t,'rocq','c','-q','Early.v')
        (t/'A.v').write_text('Require Early.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
        s=run(t,'rocq','c','-q','A.v')
        require(s.count('Closed under the global context')==2 and 'Axioms:' not in s,'assumptions')
        run(t,'rocqchk','-silent','Early')
        print('PASS both Rocq certificates and rocqchk')
        print('Only the middle y report changes, by -1 final unit. A hyperbola and a strict interior ellipse both fit.')
if __name__=='__main__':replay()
