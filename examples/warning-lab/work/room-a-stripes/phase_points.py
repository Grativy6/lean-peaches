"""Numerical illustration only. No point coordinates are proof inputs.

Find polynomial zeros by simultaneous iteration, compute the integral by
two Simpson meshes and recover each phase label independently.
"""
from pathlib import Path
from math import factorial,log,pi,prod,exp
from cmath import exp as cexp, phase
import json,sys
from word_control import coefficients,require

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes"
L=log(2)


def eval_at(f,x):
    z=0j
    for c in reversed(f):
        z=z*x+c
    return z


def integral(k,z,n):
    h=L/n
    t=0j
    for i in range(n+1):
        s=h*i
        weight=1 if i==0 or i==n else 2+2*(i%2)
        t+=weight*(2*exp(-s)-1)**k*cexp(z*s)
    return t*h/3


def read(k):
    f=coefficients(k)
    roots=[k*cexp(2j*pi*(i+.32)/k) for i in range(k)]
    for step in range(120):
        largest=0
        for i,z in enumerate(roots):
            change=eval_at(f,z)/prod(z-w for j,w in enumerate(roots) if j!=i)
            roots[i]-=change
            largest=max(largest,abs(change))
        if largest<1e-12:
            break
    require(max(abs(eval_at(f,z))/(factorial(k)*2**z.real) for z in roots)<1e-9,"polynomial residual")
    real=[z for z in roots if abs(z.imag)<1e-7]
    require(len(real)==k%2 and all(abs(z+1)<1e-7 for z in real),"real root")
    points=[]
    max_error=0
    for z in roots:
        if z.imag<=1e-7:
            continue
        require(min(abs(w-z.conjugate()) for w in roots)<1e-8,"pairing")
        g=integral(k,z,1024)
        finer=integral(k,z,2048)
        require(finer.imag>0 and abs(g/finer-1)<1e-6,"integral stability")
        angles=sum(phase(z-j) for j in range(k+1))/(2*pi)
        bonus=phase(finer)/(2*pi)
        shift=z.imag*L/(2*pi)
        turns=angles+bonus-shift
        modulus=abs(cexp(-L*z)*prod(z-j for j in range(k+1))*finer/factorial(k))
        max_error=max(max_error,abs(turns-round(turns)),abs(modulus-1))
        points.append([round(turns)]+[round(v,9) for v in [z.real,z.imag,angles,bonus,shift]])
    points.sort()
    require([q[0] for q in points]==list(range(1,k//2+1)),"phase labels")
    require(max_error<1e-7,("large error",k,max_error))
    return points,max_error


if __name__=="__main__":
    readings=json.loads((OUT/"word-control.json").read_bytes())["rows"]
    result=[]
    errors=[]
    for k in range(1,18):
        p,e=read(k)
        errors.append(e)
        row=readings[k-1]
        require(row["k"]==k,"label")
        result.append(dict(k=k,p=p,raw=row["raw"],roots=row["distinct"],q=row["q"]))
    data=json.dumps(result,separators=(',',':'))
    if sys.argv[1:]==["--data"]:
        print(data)
    else:
        require(sys.argv[1:]==[] and ('const demo='+data+';') in (HERE/'phase.html').read_text(),"illustration differs")
        print('PASS 17 examples,',sum(len(r["p"]) for r in result),'upper points, largest modulus or phase residual',max(errors))
