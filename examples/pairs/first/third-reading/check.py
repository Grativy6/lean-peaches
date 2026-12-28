"""Independent checks for the Gen 1 packet, coordinate examples and panels.
Python 3.11+, standard library only. The two optional displays are JSON.
"""
from itertools import combinations,product
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd
from tempfile import TemporaryDirectory
import json,re,subprocess,sys
import which_question as q

ROOT=Path(__file__).resolve().parent
EDGE=list(combinations(range(4),2))
P=(1,1,-1,-1)
PORCH=(1,2,-4,1)
DUST=(1,7,-3,-5)
EXTRA=(1,-2,-2,3)
LOW=(1,-1,-2,2)
PARTS=((0,),(1,),(2,),(3,),(0,1),(0,2),(0,3))
PEGS=[
 [(1,-1,0,0),(1,0,-1,0),(1,0,0,-1),(0,1,-1,0),(0,1,0,-1),(0,0,1,-1)],
 [(0,1,-2,1),(1,-2,0,1),(1,-2,1,0)],
 [(0,1,-3,2),LOW],
 [EXTRA]]
ORIGINAL_HASH='745e5da1bed103738f52573d688641c357bef13b6b583f7dcc9e4fc8abbc72ae'


def check(ok,note):
    if not ok:raise AssertionError(note)


def source():
    page=(ROOT/'original/which-question.html').read_text()
    data=[(tuple(json.loads(x)),tag) for x,tag in re.findall(r"packet:(\[[\d,]+\]),tag:'([01]+)'",page)]
    check(data==[(q.RIVAL,'000'),(q.SAME,'011'),(q.TIE,'010')],data)
    h,k=[json.loads(re.search(r"const "+key+r"=(.*);",page)[1]) for key in ['H','K']]
    check(h==list(q.CHECK)+[1,0] and k==[list(t[2])+[0,1] for t in q.DESIGNS],'row mismatch')
    return data


def older():
    raw=(ROOT/'original/test_which_question.py.txt').read_bytes()
    check(sha256(raw).hexdigest()==ORIGINAL_HASH,'unexpected original tests')
    with TemporaryDirectory(prefix='question-') as td:
        d=Path(td)
        (d/'which_question.py').write_bytes((ROOT/'which_question.py').read_bytes())
        (d/'exercise.py').write_bytes(raw)
        p=subprocess.run([sys.executable,'-B','exercise.py','-v'],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        report=p.stdout.decode(errors='replace')
        check(p.returncode==0 and 'Ran 5 tests' in report and 'OK' in report,report[-700:])
    print('PASS all five original test methods against the new reader.')


def distance(w,counts):
    return sum(n*sum(w[j] for j in part)**2 for n,part in zip(counts,PARTS,strict=True))


def clean(counts,w):
    check(min(counts)>=0,'negative number of coordinates')
    edges=[sum(n for n,part in zip(counts,PARTS,strict=True) if (a in part)!=(b in part)) for a,b in EDGE]
    return tuple(edges+[distance(P,counts),distance(w,counts)])


def columns(w):
    a,b,c,d=w
    return (a*b,-a*c,-a*d,-b*c,-b*d,c*d,0)


def criterion(w):
    a,b,c,d=w
    return len({a,b,-c,-d,0})==5 and a+b!=0


def rival(i,j):
    s=columns(DUST)
    left=[21,21,393-2*(s[j]-s[i]),21,21,21,21]
    right=left.copy()
    # Isolate twice an edge by the sum of its two singleton cuts
    # minus the cut separating both from the other two.
    for pos,sign in [(i,-1),(j,1)]:
        if pos==6:continue
        a,b=EDGE[pos]
        k=next(k for k in range(4,7) if (a in PARTS[k])==(b in PARTS[k]))
        height=7*sign*q.CHECK[pos]
        right[a]+=height
        right[b]+=height
        right[k]-=height
    one,two=clean(left,PORCH),clean(right,DUST)
    raw=list(one)
    raw[i]-=14*(q.CHECK+(1,))[i]
    check(raw[j]+14*(q.CHECK+(1,))[j]==two[j] and min(raw)>0,'invalid channel')
    check([a for a,(x,y) in enumerate(zip(raw,two)) if x!=y]==[j],'Dust edit')
    check(one[-1]==two[-1] and one[:6]!=two[:6],'rivals')
    return [i,j,left,right,raw,list(one),list(two)]


def bits():
    cases=source()
    ground=[[(17,7,47,0,0,0,0),(16,6,47,0,1,0,0)],
            [(17,7,47,0,0,0,0)]*2,[(17,7,45,0,0,0,0)]*2]
    histories=[]
    for index,(raw,tag) in enumerate(cases):
        originals=[clean(ground[index][b],w) for b,w in enumerate([PORCH,DUST])]
        histories.append([list(raw),tag,[list(o) for o in originals]])
        for n in range(4):
            for label in map(''.join,product('01',repeat=n)):
                for t in range(20,27):
                    ok=[]
                    for b,y in enumerate(originals):
                        cost=sum(a!=c for a,c in zip(raw,y))+sum(s!=str(b) for s in label)
                        if cost<=1:ok.append(y)
                    seen=q.inspect_packet(raw,label,t)
                    check([tuple(map(int,x['original_squares'])) for x in seen['explanations']]==ok,'original list')
                    votes={y[0]<=t for y in ok}
                    decision=('outside_model' if not votes else 'open' if len(votes)==2 else 'yes' if True in votes else 'no')
                    check(decision==seen['conclusion'],'cutoff')
    return histories


def catalog():
    triples=bits()
    rows=[rival(i,j) for i,j in product(range(7),repeat=2) if i!=j]
    check(distance(EXTRA,[17,7,47,0,0,0,0])==233,'porch')
    check(distance(EXTRA,[16,6,47,0,1,0,0])==229,'dust')
    for i,j,l,r,raw,y,z in rows:
        histories=q.inspect_packet(raw)['explanations']
        check([list(map(int,h['original_squares'])) for h in histories]==[y,z],(i,j))
    return dict(cases=triples,rivals=rows,plans=PEGS)


def signals(ws):
    return len(set(zip(*(columns(w) for w in ws))))==7


def physical(data):
    styles=[]
    tally=0
    for a,b,c in product(range(-8,9),repeat=3):
        w=a,b,c,-a-b-c
        col=columns(w)
        check((len(set(col))==7)==criterion(w),('rule',w))
        if sum(map(abs,w))>16 or next((v for v in w if v),0)<=0:continue
        tally+=1
        for i,j,l,r,_,_,_ in data['rivals']:
            check(distance(w,r)-distance(w,l)==14*(col[i]-col[j]),('movement',w,i,j))
        if gcd(*w)==1:styles.append(w)
    print('PASS',tally,'balanced readings up to reversal through eight pairs, on all 42 ordered rivals.')
    results=[]
    for m,plan in enumerate(PEGS,1):
        check(signals(plan) and max(sum(map(abs,w)) for w in plan)<=2*m,plan)
        choices=[w for w in styles if sum(map(abs,w))<=2*m]
        for n in range(1,len(plan)+1):
            good=sum(signals(x) for x in combinations(choices,n))
            if n!=len(plan):check(not good,('smaller plan',m,n,good))
            else:results.append((m,len(choices),n,good))
    check(results==[(1,6,6,1),(2,21,3,364),(3,61,2,276),(4,121,1,16)],results)
    print('PASS (capacity, primitive choices, least readings, optimal sets)',results)


def fractions():
    row=[F(x,17) for x in q.RIVAL]
    check(q.inspect_packet(row,cutoff='23/17')['conclusion']=='open','rational cutoff')
    check(q.inspect_packet(row,cutoff='24/17')['conclusion']=='yes','rational rule')
    total=0
    for widths in [(0,)*7,(1,2,3,4,5,6,7),(0,0,0,0,0,2,0),(3,0,0,9,1,1,0)]:
        for bit,w in enumerate((PORCH,DUST)):
            good=tuple(F(x,17) for x in clean(widths,w))
            for j in range(8):
                for value in (F(-2,5),good[j]+F(1,19),F(0),F(10**20+3,7)):
                    bad=list(good)
                    bad[j]=value
                    got=q.inspect_packet(bad,str(bit)*3)
                    check(got['original_squares']==list(map(str,good)),'fractional example')
                    total+=1
    print('PASS',total,'rational and collapsed controls, including negative received readings.')


def display(data):
    return 'const sample = '+json.dumps(data,separators=(',',':'))+';\n'


if __name__=='__main__':
    older()
    data=catalog()
    check((ROOT/'samples.js').read_text()==display(data),'screen data')
    print('PASS three original packets with all labels up to length three and seven cutoffs, 315 cases.')
    physical(data)
    fractions()
