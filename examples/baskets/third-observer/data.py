"""Check seven pooled records and enumerate distinct triples via the winning quintets."""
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

A,BETA,C=31,143,271
def sheet():
    s=io.StringIO(newline='')
    out=csv.writer(s,lineterminator='\n')
    out.writerow(['observers','mask','retained_x','winning_quintets','ellipse_ids_after_Y4_loss','verdict'])
    for k in range(1,4):
        for t in combinations(list(zip('ABC',[A,BETA,C])),k):
            m=0
            for _,i in t:m|=i
            names=''.join(n for n,_ in t)
            w,b=classify(m)
            out.writerow([names,m,' '.join(map(str,labels(m))),' '.join(map(str,w)),
                          ' '.join(map(str,b)),'survives'if w else 'fails'])
    return s.getvalue()
def triples():
    # Enumerate x quintets as subsets, removing the winners before searching for losing pairs.
    pool=sorted(code(xs)for xs in combinations(range(1,12),5))
    accepted=[any(m&w==w for w in W)for m in range(2048)]
    left=[s for s in pool if not accepted[s]]
    must(len(left)==410 and len(pool)==462,'inventory')
    for i,a in enumerate(left):
        for j in range(i+1,len(left)):
            b=left[j];ab=a|b
            if accepted[ab]:continue
            for k in range(j+1,len(left)):
                c=left[k]
                if accepted[a|c] or accepted[b|c] or not accepted[ab|c]:continue
                yield (a,b,c)
def summary():
    # Compare a deterministic sequence, not just a case count.
    total=0;by_size=[0]*12;by_common=[0]*6
    digest=hashlib.sha256()
    for a,b,c in triples():
        by_size[(a|b|c).bit_count()]+=1
        by_common[(a&b&c).bit_count()]+=1
        total+=1
        digest.update(f'{a} {b} {c}\n'.encode())
    return total,by_size,by_common,digest.hexdigest()
def main():
    must(E['timePlaces']==12 and len(clock)==15,'clock')
    for i,t in enumerate(clock):
        j=2*i+1 if i<11 else 2*i-13
        must(stamp(2*t-1,i>=11,j)<0<stamp(2*t+1,i>=11,j),'parent cell')
    for lang,ext in [('lean','.lean'),('rocq','.v')]:sources(lang,ext)
    for rival in E['rivals']:check_ellipse(rival)
    for m in range(2048):classify(m)
    must((ROOT/'examples/seven.csv').read_bytes()==sheet().encode(),'report')
    print(sheet(),end='')
    must(all(set(labels(x))=={1,2,3,4,i}for x,i in zip((A,BETA,C),(5,8,9))),'record')
    must([classify(m)for m in (A|BETA,A|C,BETA|C)]==[([],[18]),([],[19]),([],[21])],'pairs')
    must(classify(A|BETA|C)==([19],[]) and labels(W[18])==(1,3,5,8,9),'triple')
    print('PASS all 2048 classifications, 31 exact ellipses and both tables. All pairs lose after the same Y4 erasure.')
    n,seq,inter,h=summary()
    must(sum(seq)==sum(inter)==n and seq[:7]==[0]*7,'lower bound')
    print('Unordered candidate triples of individual misses',math.comb(410,3))
    print('Qualifying triples',n,'by union size 0..11',seq,'by shared size 0..5',inter)
    print('Ordered output SHA256',h)
    print('The full count is a finite experiment. The named example and seven-label lower bound are formal theorems.')
if __name__=='__main__':main()
