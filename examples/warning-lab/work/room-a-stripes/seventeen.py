"""Propose interpolation covers for the twins. Only the checked formulas
and trees contribute to the proof. The proposal routine is untrusted.
"""
from pathlib import Path
import sys
from local import Census

HERE=Path(__file__).resolve().parent
K=9985152333594297462852007050927693361216
SMALL=K%(1<<83)-17


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def vf(n):
    return n-n.bit_count()


def product_price(a,d,c):
    if c>=a:
        return d+vf(a)+vf(c-a)
    return vf(a)-vf(a-c-1)


def values(x,c,weights,mask):
    p,b,dp,db=1,x,0,1
    for i in range(1,c+1):
        f=x-i
        w=weights[i]&mask
        p,b,dp,db=((f*p+w*b)&mask,f*b&mask,(p+dp*f+w*db)&mask,(b+f*db)&mask)
    return p,dp


def propose(a,c,d,H,v,weights):
    x=a
    q=v-d
    mask=(1<<(q+H))-1
    for _ in range(H+1):
        p,der=values(x,c,weights,mask)
        need(p%(1<<v)==0 and (der&-der)==1<<q,('linear',a,c,d,H,v))
        if not p:
            return x
        x=(x-(p>>q)*pow(der>>q,-1,1<<H))% (1<<H)
    raise ArithmeticError(('Newton',a,c,d,H))


def find(k):
    # The old recurrence at a higher precision, including corrections
    # beyond address 258. Use ordinary bit lengths throughout.
    weights=[1]
    for i in range(1,500):
        weights.append(weights[-1]*(-2)*(k+1-i)//i)
    census=Census(k,420)
    rows={}
    def visit(a,d):
        need(d<180,('depth',a,d))
        deg,mu,last=census.degree(a,d)
        for H in range(max(d,k.bit_length()),max(d,k.bit_length())+14):
            n=H-d
            c=mu+n
            x=0
            if (c-a)//(1<<d)+last==0:
                code=0
            else:
                c=mu+2*n
                if (c-a)//(1<<d)+last!=1:
                    break
                v=product_price(a,d,c)+mu-d
                x=propose(a,c,d,H,v,weights)
                if c<x<=k:
                    continue
                code=1+(values(a,c,weights,(1<<(v+1))-1)[0]>>v)
            v=product_price(a,d,c)+mu-d
            if not (d>0 and d<=v and c<=k and c<a+(1<<d)):
                break
            need(deg==(code!=0)+(k-a)//(1<<d)-(c-a)//(1<<d),'degree')
            rows[a,d]=(c,v,code,H,x)
            return
        visit(a,d+1)
        visit(a+(1<<d),d+1)
    visit(0,0)
    return rows


def deficit(rows):
    return sum(int(a<=c)-int(code!=0) for (a,d),(c,v,code,H,x) in rows.items())-1

def expression(k,wanted):
    rows=find(k)
    need(deficit(rows)==wanted,('count',k))
    def subtree(a,d):
        if (a,d) in rows:
            return '(.leaf '+' '.join(map(str,rows[a,d]))+')'
        left=subtree(a,d+1)
        right=subtree(a+(1<<d),d+1)
        return f'(.fork {left} {right})'
    return subtree(0,0)


HEAD="""import LaneTest

/- Proposals from seventeen.py. Every region is checked in Lean. -/
namespace Stripes.Lanes
open Stripes.Tree
set_option maxHeartbeats 70000000
set_option maxRecDepth 60000

"""


def generate():
    for j in (0,1,5):
        cost=0 if j==5 else 2
        body=HEAD+f'def cover{j} : Cover :=\n  '+expression(K+(j<<136),cost).replace(" (.leaf","\n  (.leaf")
        body+=f'\n\ntheorem verified{j} : total (atBit {j}) {cost} cover{j} := by decide +kernel\n'
        yield HERE/f'LanePoint{j}.lean',body+'\nend Stripes.Lanes\n'
    for first in range(0,44,4):
        blocks=',\n  '.join(expression(SMALL+j,0).replace(' (.leaf','\n    (.leaf') for j in range(first,first+4))
        body=HEAD+f'def group{first} : List Cover := [\n  '+blocks+']\n\n'
        body+=f'theorem checked{first} : verify (twin+{first}) group{first} ∧ group{first}.length=4 := by decide +kernel\n'
        yield HERE/f'LaneGroup{first}.lean',body+'\nend Stripes.Lanes\n'


if __name__=='__main__':
    need(sys.argv[1:] in ([],['--emit']),'usage')
    data=list(generate())
    if sys.argv[1:]:
        need(all(not file.exists() for file,_ in data),'proposals already exist')
        for file,text in data:
            with file.open('x',encoding='utf-8',newline='\n') as f:
                f.write(text)
    for file,text in data:
        need(file.read_text()==text,('mismatch',file.name))
    print('Matched 44 smaller covers and 3 larger controls.')
