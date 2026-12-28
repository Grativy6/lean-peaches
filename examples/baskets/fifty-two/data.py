"""Check the named proof tables against each other, the witnesses and the old survey."""
from pathlib import Path
from itertools import combinations
import hashlib,json,re,sys,csv,io,math
ROOT=Path(__file__).resolve().parent
OLD='d7749a177c503485aa9af84a402857424ba93ccad1516eb6f42b788af13c2d3e'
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
def sheet():
    s=io.StringIO(newline='')
    out=csv.writer(s,lineterminator='\n')
    out.writerow(['mask','x_changes','verdict','winner_id','ellipse_ids_after_erasing_Y4','separating_row'])
    for x in combinations(range(1,12),5):
        m=code(x);w,b=classify(m)
        out.writerow([m,' '.join(map(str,x)),'survives'if w else 'fails',w[0]if w else '',
                      ' '.join(map(str,b)),'yes'if m in U else 'no'])
    return s.getvalue()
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
def check_prior(path):
    b=Path(path).read_bytes()
    must(hashlib.sha256(b).hexdigest()==OLD,'original survey digest')
    old=json.loads(b)
    must([r['x']for r in old]==[list(t)for t in combinations(range(1,12),5)],'old order')
    must([code(r['x'])for r in old if 's'in r]==W,'old winners')
    print('PASS original survey digest',OLD,'and all 462 outcomes agree')
def main():
    must(E['timePlaces']==12 and len(clock)==15,'clock')
    for i,t in enumerate(clock):
        j=2*i+1 if i<11 else 2*i-13
        must(stamp(2*t-1,i>=11,j)<0<stamp(2*t+1,i>=11,j),'parent')
    for lang,ext in [('lean','.lean'),('rocq','.v')]:sources(lang,ext)
    must(len(set(W))==len(W)==52 and all(i.bit_count()==5 and i<2048 for i in W),'winners')
    must(len(set(B))==len(B)==31 and len(set(U))==len(U)==31,'rivals')
    for rival in E['rivals']:check_ellipse(rival)
    print('PASS both sources share the tables and all 31 integer witnesses. Each fits exactly its recorded x set and Y1..Y3.')
    must(all(classify(m)[1]==[j+1]and len(labels(m))==5 for j,m in enumerate(U)),'private')
    must(all(classify(m|t)[0]for m,t in combinations(U,2)),'separation')
    print('PASS the 465 pairwise unions of private rows each contain a winner.')
    allm=list(range(2048))
    counts=[sum(len(labels(m))==k and bool(classify(m)[0])for m in allm)for k in range(12)]
    print('PASS 2048 masks. Winners by x count, from zero to eleven:',counts)
    must(counts[5]==52 and len(list(combinations(range(11),5)))==462,'totals')
    print('Five-x frequencies',*[sum(i in labels(m)for m in W)for i in range(1,12)])
    must((ROOT/'examples/designs.csv').read_bytes()==sheet().encode(),'sheet')
    print('PASS 462-row design sheet')
    if len(sys.argv)==2:check_prior(sys.argv[1])
if __name__=='__main__':main()
