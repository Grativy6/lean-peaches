"""Independent survey of minimum groups with two through five observers."""
from pathlib import Path
from itertools import combinations
import hashlib,json,re,sys,csv,io,math
ROOT=Path(__file__).resolve().parent

E=json.loads((ROOT/'examples/evidence.json').read_text())
W=E['winners']
B=[r['mask']for r in E['rivals']]
U=[r['private']for r in E['rivals']]
clock=E['xtimes']+E['ytimes']
S=10**12
def must(flag,label):
    if not flag:raise ValueError(label)
def labels(m):
    return tuple(i+1 for i in range(11)if m&(1<<i))
def code(xs):return sum(2**(i-1) for i in xs)
def classify(m):
    w=[j+1 for j,x in enumerate(W)if x&m==x]
    b=[j+1 for j,x in enumerate(B)if x&m==m]
    must(bool(w)!=bool(b),('overlap or missing',m))
    return w,b
def stamp(tick,axis,j):
    # Twice the time scale. Use the original two pivot arms directly.
    L=2*S;d=1396*L;w=d-497*tick
    x,y,p,q=641*d-w,148*d+w,396*d-w,438*d+w
    a,b=308*x-379*y,874*q+1078*p
    h=2*(x*q+y*p)
    num=(p*a+x*b-844*h)if axis==0 else (q*a-y*b+87*h)
    return 20*num-j*h
def row_value(row,tick):
    a,b,c=row
    return a*(2*S)**2+b*tick*(2*S)+c*tick*tick
def check_ellipse(r):
    p,q,h=([int(x) for x in rr]for rr in r['coefficients'])
    a,b,c=p;d,e,f=q;g,k,l=h
    must(g>0 and k*k-4*g*l<0,'ellipse discriminant')
    must(a*(e*l-f*k)+b*(f*g-d*l)+c*(d*k-e*g)!=0,'volume')
    for o,j,v in (p,q):
        must(j*g-o*k>2*abs(v*g-o*l)+abs(v*k-j*l),'increasing')
    hits=0
    for i,t in enumerate(clock):
        w=2*i+1 if i<11 else 2*i-13
        def diff(k):return 20*row_value(p if i<11 else q,k)-w*row_value(h,k)
        got=diff(2*t-1)<=0<=diff(2*t+1)
        if i<11:hits+=int(got)<<i
        else:must(got==(i<14),'wrong y')
    must(hits==r['mask'],('maximal ellipse hits',hits,r['mask']))
def sources(lang,ext):
    def load(name):return (ROOT/lang/(name+ext)).read_text()
    layouts=load('Layouts')
    for name,target in (('winners',W),('maximal',B),('privateRows',U)):
        table=re.search(r'\b'+name+r'\s*:\s*[^\n]+:=\s*\[([^\]]*)\]',layouts)
        must(table and list(map(int,re.findall(r'\d+',table[1])))==target,(lang,name))
    tests=load('Winners')
    for i,m in enumerate(W,1):
        must(re.search(r'\bwin'+str(i)+r'_law : Wins '+str(m)+r'\b',tests),(lang,'winner',i))
    rival='\n'.join(load(n)for n in ['Escapes','EscapesII','EscapesIII','EscapesIV'])
    for i,b in enumerate(E['rivals'],1):
        block=rival.split('escape'+str(i)+'_law : Defeat ')[1]
        must(int(re.match(r'\d+',block)[0])==b['mask'],(lang,'mask',i))
        rows=[re.findall(r'-?\d+',z) for z in re.findall(r'mkQ ([^.\n]+)',block)[:3]]
        must(rows==b['coefficients'],(lang,'rival',i))
    sources=load('ExactCell')
    for i,t in enumerate(clock):
        title=('X'+str(i+1)) if i<11 else ('Y'+str(i-10))
        must('source'+title+'_law : Source origin'+title[0]+' '+str(2*i+1 if i<11 else 2*i-13)+' '+str(t) in sources,(lang,'clock',i))


from collections import Counter
from functools import reduce
from operator import or_
from functools import cache

@cache
def families():
    # Core and petals are disjoint. In a minimal group their choice specifies every row.
    # An ordering of the same observers never counts as a new group.
    catalog=[]
    cells=range(1,12)
    for core in combinations(cells,4):
        x=code(core)
        extra=[t for t in cells if t not in core]
        for n in range(2,6):
            for private in combinations(extra,n):
                petals=code(private)
                union=x|petals
                wins=[w for w in W if (union&w)==w]
                if wins and all((petals&w)==petals for w in wins):
                    catalog.append((n,x,petals))
    return sorted(catalog,key=lambda row:(row[0],row[1]|row[2],-row[2]))

def team(core,petals):
    return [core|(1<<(i-1)) for i in labels(petals)]
def fmt(seq):return ' '.join(map(str,seq))

def ledger():
    buf=io.StringIO(newline='')
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['observers','group','common_x','private_x','design_masks','union_mask','winner_ids','ellipse_ids_on_each_omission'])
    counter=Counter()
    for n,x,y in families():
        rows=team(x,y)
        counter[n]+=1
        must(len(rows)==n and len(set(rows))==n,'distinct rows')
        must(all(r.bit_count()==5 for r in rows),'width')
        must(all(a&b==x for a,b in combinations(rows,2)),'same intersection')
        must(reduce(or_,rows)==x|y and (x|y).bit_count()==n+4,'union')
        wins,bad=classify(x|y)
        must(wins and not bad,'complete')
        answers=[]
        for i in labels(y):
            yes,no=classify((x|y)^(1<<(i-1)))
            must(no and not yes,'deletion')
            answers.append(fmt(no))
        out.writerow([n,counter[n],fmt(labels(x)),fmt(labels(y)),fmt(rows),x|y,fmt(wins),' | '.join(answers)])
    return buf.getvalue()

def groups():
    rows=[47,59,171,299]
    export=io.StringIO(newline='')
    out=csv.writer(export,lineterminator='\n')
    out.writerow(['team','mask','binary','x_changes','winners','ellipses_after_Y4_loss'])
    for n in range(1,5):
        for subset in combinations(range(4),n):
            m=reduce(or_,[rows[i]for i in subset]); yes,no=classify(m)
            must(bool(yes)==(n==4),'quartet')
            out.writerow([''.join('ABCD'[i]for i in subset),m,bin(m)[2:],fmt(labels(m)),fmt(yes),fmt(no)])
    return export.getvalue()

def main():
    must(E['timePlaces']==12 and len(clock)==15,'precisions')
    for i,t in enumerate(clock):
        j=2*i+1 if i<11 else 2*i-13
        must(stamp(2*t-1,i>=11,j)<0<stamp(2*t+1,i>=11,j),'parent clock')
    for lang,ext in [('lean','.lean'),('rocq','.v')]:sources(lang,ext)
    for rival in E['rivals']:check_ellipse(rival)
    for m in range(2048):classify(m)
    must([w for w in W if w&511==w]==[405],'only key')
    must(all(t in families() for t in [(2,23,384),(3,15,400),(4,43,404),(5,106,405)]),'construction')
    print(groups(),end='')
    must((ROOT/'examples/quartet.csv').read_bytes()==groups().encode(),'quartet sheet')
    must((ROOT/'examples/minimum.csv').read_bytes()==ledger().encode(),'minimum sheet')
    print('PASS 2048 classifications, all 31 rivals and all 15 nonempty groups in the quartet.')
    for n in range(2,6):
        matches=[(x,y)for k,x,y in families()if n==k]
        print(n,'observers from',math.comb(11,4)*math.comb(7,n),'candidates,',len(matches),'minimum families,',
              len(set(x|y for x,y in matches)),'distinct unions')
    print('The counts of minimum families are a separate finite enumeration. The formal results cover existence, sharp cost and structure.')
if __name__=='__main__':main()
