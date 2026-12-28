"""Rebuild five rounded tables and compare the finite Lean/Rocq certificates."""
from crosscheck import joint,fit
from fractions import Fraction as F
from verify import ROOT,run,require,digest
from pathlib import Path
import re,shutil,tempfile

def tables():
    for digits in [4,6,8,9]:
        n=10**digits
        src=[joint(F(i,4)) for i in range(5)]
        pairs=[tuple(round(n*u) for u in p) for p in src]
        rank,coefs=fit([tuple(F(q) for q in p) for p in pairs])
        a,b,c,d,e,f=coefs
        delta=b*b-4*a*c
        det=4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
        require(rank==5 and delta*det!=0 and (delta>0)==(digits in (6,9)),'classification')
        require(all(abs(u*n-v)<F(1,2) for p,q in zip(src,pairs) for u,v in zip(p,q)),'tie')
        yield digits,n,pairs,coefs,delta>0

def statements():
    def lit(z):return str(z) if z>=0 else '('+str(z)+')'
    for digs,n,ps,coeff,hyp in tables():
        terms=' '.join('('+str(x)+','+lit(y)+')' for x,y in ps)
        body='Certified '+str(n)+' '+terms+' '+' '.join(map(lit,coeff))+' '+str(hyp).lower()
        yield 'round'+str(digs),body

def replay():
    with tempfile.TemporaryDirectory() as path:
        t=Path(path)
        for language,ext in [('Lean','lean'),('Rocq','v')]:
            name='Rounded.'+ext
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
        keys=['Rounded.'+k for k,_ in terms]
        run(t,'lean','-DwarningAsError=true','-o','Rounded.olean','Rounded.lean')
        (t/'A.lean').write_text('import Rounded\n'+''.join('#print axioms '+k+'\n' for k in keys))
        info=run(t,'lean','A.lean').strip().splitlines()
        require(len(info)==len(keys),'Lean reports')
        for key,row in zip(keys,info):
            print(row)
            m=re.fullmatch("'"+key+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",row)
            require(m and (not m[1] or set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'}),key)
        dest=t/'r.ndjson'
        with dest.open('xb') as stream:run(t,'leanexport','Rounded','--',*keys,stream=stream)
        sha=digest(dest)
        require('Lean default kernel accepts' in run(t,'leanchecker','--from-export',str(dest)),'kernel')
        l4l=run(t,'lean4lean','-v','--import',str(dest))
        require(sha==digest(dest) and all('adding thmDecl '+k in l4l for k in keys),'second proof reader')
        print('PASS two Lean readers',sha)
        run(t,'rocq','c','-q','Rounded.v')
        (t/'A.v').write_text('Require Rounded.\n'+''.join('Print Assumptions '+k+'.\n' for k in keys))
        s=run(t,'rocq','c','-q','A.v')
        require(s.count('Closed under the global context')==4 and 'Axioms:' not in s,'assumptions')
        run(t,'rocqchk','-silent','Rounded')
        print('PASS four Rocq certificates and rocqchk')
        for digits,n,p,c,h in tables():
            print(digits,'decimal places, rank 5, no rounding ties,','hyperbola' if h else 'ellipse')
if __name__=='__main__':replay()
