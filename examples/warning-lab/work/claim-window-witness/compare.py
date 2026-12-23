"""Compare all sixteen root prefixes. The counts of binary patterns
are finite diagnostics. The universal implication uses Lean separately.
"""
import json,subprocess,os,sys,re
from math import comb
from pathlib import Path
from hashlib import sha256
W=1048578
def need(p,msg):
    if not p:raise ValueError(msg)

def output(argv):
    p=subprocess.run(argv,capture_output=True,check=True,timeout=900,stdin=subprocess.DEVNULL)
    need(not p.stderr,p.stderr[:350])
    return p.stdout.splitlines()

def compare():
    direct={}
    for line in output([os.environ.get('GP','gp'),'-fq','-s','192M','roots16.gp']):
        i,r=line.split()
        direct[int(i)]=int(r,16)
    need(set(direct)==set(range(16)),'inputs')
    print('PASS GP roots and polynomial',flush=True)
    exact=output(['lean','-j1','--run','EmitRuns.lean'])
    need(len(exact)==16,'length')
    feed=sha256()
    screen=[]
    flags=[]
    for i,line in enumerate(exact):
        j,limbs=line.split(maxsplit=1)
        raw=b''.join(int(w).to_bytes(8,'little') for w in limbs.split())
        x=int.from_bytes(raw,'little')
        need(i==int(j) and x==direct[i],i)
        feed.update(raw)
        low=bin(x)[2:].zfill(W)[::-1]
        # Compute runs from literal digits with a separate check using
        # bitwise shifts. A flag uses only digits inside the known width.
        counts=[]; bits=x; top=-1; sites=[]
        for length in range(1,32):
            bits&=~(x>>length)
            m=bits%2**(W-length)
            counts.append(m.bit_count())
            if not m:continue
            top=length
            first=(m&-m).bit_length()-1
            sites=[first,m.bit_length()-1]
        need(15<=top<=30,(i,'top'))
        stamps=[j.start() for j in re.finditer('10{'+str(top)+'}',low)]
        need(len(stamps)==counts[top-1] and sites==[min(stamps),max(stamps)],i)
        row=[]
        for u in stamps:
            n=x%2**(u+1)
            need(n.bit_length()==u+1 and n%16==i and low[u+top+1]=='1',(i,u))
            mod=131071
            c=sum(comb(n%mod,j) for j in range(17))%mod
            row.append(dict(u=u,last=n%2**32,rem=c,above=low[u+1+top:u+9+top][::-1],
                            below=low[max(0,u-7):u+1][::-1]))
            if top>=21:flags.append((i,u,top,c))
        screen.append(dict(i=i,bits=x.bit_length(),counts=counts,top=top,sites=row))
    need([(i,u,h) for i,u,h,_ in flags]==[(0,317810,21),(1,5,30),(6,642368,21),(9,179515,21)],'ties')
    print('PASS matched all',16*W,'bits. Limb fingerprint',feed.hexdigest())
    print('Leading positions (branch, u, zero run, count mod 131071)',flags)
    print('Combined masks at 20,21,22,30,31 zeros',[sum(q['counts'][m-1] for q in screen) for m in (20,21,22,30,31)])
    data=json.dumps(screen,separators=(',',':'))+'\n'
    file=Path('runs.json')
    if '--save' in sys.argv:
        with file.open('x') as f:f.write(data)
    need(file.read_text()==data,'display mismatch')
    print('PASS all displayed mask counts and longest runs')

if __name__=='__main__':compare()
