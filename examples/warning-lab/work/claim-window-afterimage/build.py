"""Candidate generator only. Lean will check the list without trusting the search."""
from math import factorial,prod
from pathlib import Path
import json

def depth(a):
    if not a:raise ArithmeticError('zero')
    return (a&-a).bit_length()-1

def amount(n,k):
    term=s=1
    for j in range(1,k+1):
        term=term*(n-j+1)//j
        s+=term
    return s

def strips(k):
    leaves=[]
    def visit(a,q):
        vals=[]
        flat=rate=True
        for j in range(k+1):
            A=amount(a+q*j,k)
            vals.append(A)
            if not j:
                v=depth(A);continue
            if j==1:m=depth(A-vals[0])
            flat=flat and depth(A)==v
            g=j.bit_length()-1
            rate=rate and depth(A-vals[j-(1<<g)])==m+g
            if not flat and not rate:break
        if flat:return
        if rate:leaves.append((a,q,m));return
        if q>2**24:raise ArithmeticError('long search')
        visit(a,q*2)
        visit(a+q,q*2)
    visit(0,1)
    return leaves

def search(k,b):
    f=factorial(k);w=depth(f)
    def scaled(n):
        c=s=1;mask=(1<<(b+w))-1
        for j in range(1,k+1):
            c=c*(n-j+1)&mask
            s=(s*j+c)&mask
        return s
    rows=[]
    for a,q,m in strips(k):
        if scaled(a)%(1<<(w+m)):continue
        for step in range(b-m):
            if scaled(a) >> (w+m+step)&1:
                a+=q<<step
        if scaled(a):raise ArithmeticError((k,a,q,m))
        rows.append(a)
    return sorted(rows)

HERE=Path(__file__).resolve().parent
def need(test,reason):
    if not test:raise ArithmeticError(reason)
def price(x,rs):
    return sum(depth(x-y) for y in rs if x!=y)
def pick(k):
    # A proposal only. All tables are checked in Lean.
    b=2*k+4
    rs=search(k,b)
    need(len(rs)==k-2,("deficit",k,len(rs)))
    w=depth(factorial(k))
    V=max(price(x,rs) for x in rs)
    E=b+w-V
    # First three coefficients in descending order by the falling factorial recurrence.
    a=c=0
    for j in range(k):a,c=a-j,c-j*a
    c+=k*(a+k-1)+k*(k-1)
    a+=k
    u=a+sum(rs)
    v=c+u*sum(rs)-(sum(rs)**2-sum(x*x for x in rs))//2
    Q=lambda n:n*n+u*n+v
    # Propose a finite precision by inspecting the quadratic. The tree has to
    # cover every row and certify constancy of every cell where it stops.
    peak,center=max((depth(Q(n)),-n) for n in range(1<<14))
    center=-center
    m=peak+1
    h=max(sum(depth(x-j) for x in rs) for j in range(3))
    need(m+1+h<=E,("raise sample depth",k,m,h,E))
    modulus=1<<(m+1+h)
    u%=modulus
    v%=modulus
    for j in range(3):
        residual=factorial(k)*amount(j,k)-prod(j-x for x in rs)*Q(j)
        need(residual%modulus==0,("probe",k,j))
    common=lambda x:max(depth(x-y) for y in rs if x!=y)
    def dmin(x,e):
        return max(common(x)+1,1+e//2,1+e-depth(2*x+u))
    leaves=[]
    def branch(a,d):
        near=[x for x in rs if x%(1<<d)==a]
        x=near[0] if near else a
        e=depth(Q(x))
        t=min(m,d,depth(2*x+u))
        if e<m and d+t>e and len(near)<=1 and d>=dmin(x,e):
            Vx=price(x,rs)
            f=Vx+e-w
            live=bool(near)
            value=f+d if live else f
            need(value>=0 and value+w+(not live)<=E and (not live or f+ k.bit_length()-1>=0),("cost",k,x))
            leaves.append(dict(a=a,d=d,live=live,i=rs.index(x) if live else -1,h=value,c=Vx,e=e,t=t))
            return len(leaves)-1
        if d>18:raise ArithmeticError(("tree",k,d,a))
        return [branch(a,d+1),branch(a+2**d,d+1)]
    tree=branch(0,0)
    L=max(z['h'] for z in leaves if z['live'])
    dead=max((z['h'] for z in leaves if not z['live']),default=-1)+1
    total=sum(1<<(k.bit_length()-1+z['h']-z['d']) for z in leaves if z['live'])
    return dict(k=k,w=w,m=m,E=E,u=u,v=v,b=b,V=V,h=h,rs=[str(x) for x in rs],leaves=leaves,
                tree=tree,L=L,dead=dead,B=max(L,dead),total=total,center=center)

def classes(d,b):
    out=[]
    kk=d['k'].bit_length()-1
    for z in d['leaves']:
        m=z['d']
        if z['live'] and b>=z['h']:
            out.append(1<<(kk+z['h']-m))
        elif z['live'] or b<=z['h']:
            out.append(1<<(kk+b-m) if m<=kk+b else int(z['a']<1<<(kk+b)))
        else:out.append(0)
    return out

def layout(d):
    k=d['k']
    def emit(cell,indent):
        if isinstance(cell,int):
            z=d['leaves'][cell]
            root=f"Tree.live (node{k} {z['i']})" if z['live'] else "Tree.fixed"
            return f"({root} {z['h']} {z['e']} {z['t']})"
        L,R=cell
        return "(Tree.branch\n"+" "*indent+emit(L,indent+2)+"\n"+" "*indent+emit(R,indent+2)+")"
    defn=lambda x:f"0x{int(x):x}"
    block='  '+',\n  '.join(map(defn,d['rs']))
    return f"""import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data{k} : Plan := ⟨{k},{d['w']},[
{block}],{d['u']},{d['v']},{d['m']},{d['E']}⟩

def node{k} (j : ℕ) := data{k}.xs[j]?.getD 0

def tree{k} : Tree :=
  {emit(d['tree'],4)}

theorem samples{k} : Proof data{k} {d['b']} {d['V']} {d['h']} := by decide +kernel
theorem table{k} : accepts data{k} tree{k} 0 0=true := by decide +kernel
theorem verified{k} : Valid {k} tree{k} 0 0 := by
  obtain ⟨_,_,law⟩ := samples{k}.fits
  exact verify law _ _ _ table{k}

end Window.Spill
"""
def save(path,txt):
    if not path.exists():
        with path.open('xb') as f:f.write(txt.encode())
    need(path.read_bytes()==txt.encode(),'different file '+str(path))

def card(k):
    a=pick(k)
    save(HERE/f"Plan{k}.lean",layout(a))
    c=a['center']
    rs=list(map(int,a['rs']))
    d=max(depth(x-c) for x in rs)+1
    M=a['w']-price(c,rs)
    t=a['m']-1-M
    series=[]
    for b in range(a['B']+3):
        sizes=classes(a,b)
        living=sum(n for n,z in zip(sizes,a['leaves']) if z['live'])
        total=sum(sizes)
        series.append([living,total-living])
    print(k,len(rs),'continuing classes,',len(a['leaves'])-len(rs),'fixed cells,',
          a['L'],a['dead'],a['total'],'at depth',a['B'])
    return dict(k=k,c=c,d=d,M=M,t=t,L=a['L'],G=a['dead'],C=a['total'],series=series)

if __name__=='__main__':
    series=[card(k) for k in [14,29,46,27,91,123]]
    save(HERE/'cells.json',json.dumps(series,indent=1)+'\n')
    print('PASS all six plans and display tables')
