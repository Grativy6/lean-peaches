"""Replay all six-bit transcripts by looking up compatible records. Verify the collision tables."""
from pathlib import Path
from itertools import permutations, combinations, product
from collections import Counter, defaultdict
import csv, re, hashlib, json
ROOT=Path(__file__).resolve().parent
def must(flag,note):
    if not flag: raise ValueError(note)
def ledger():
    pools=defaultdict(list)
    with (ROOT/'examples/teams.csv').open() as f:
        for r in csv.DictReader(f):
            if r['observers']!='4':continue
            u=int(r['union_mask'])
            core=sum(1<<(int(i)-1) for i in r['common_x'].split())
            xs=list(map(int,r['design_masks'].split()))
            must(len(set(xs))==len(xs)==4 and u.bit_count()==8 and core.bit_count()==4, 'shape')
            must(all(x&u==x and x.bit_count()==5 for x in xs),'pool')
            must(all(a&b==core for a,b in combinations(xs,2)),'shared core')
            pools[u].append((core,sorted(xs)))
    return {u:sorted(v) for u,v in sorted(pools.items())}


def talk(ts,xs):
    if len(ts)==1: return ts[0][0],'-','-'
    # Determine local pair membership from the printed rows, separately per seat.
    def pair(x):return ''.join(str(j) for j,(_,rs) in enumerate(ts) if x in rs)
    p=list(map(pair,xs))
    first=[int(x in ('04','13','23','24','34'))for x in p]
    extra=[int(x in ('02','03','13','23','34'))for x in p[2:]]
    n=sum(first)
    must(n in (1,2,3),'invalid total')
    win=int(first[2:]==extra) if n==1 else 2 if n==2 else (3 if extra==[1,1] else 4)
    return ts[win][0],''.join(map(str,first+extra)),'ABCDCD'

def barriers():
    d=json.loads((ROOT/'examples/triangles.json').read_text())
    edges=list(combinations(range(5),2))
    stars=[[i for i,e in enumerate(edges) if v in e] for v in range(5)]
    deck=[[v,*p] for v in range(5) for p in permutations(stars[v])]
    for lang,ext in [('lean','.lean'),('rocq','.v')]:
        text=(ROOT/lang/('PairsTable'+ext)).read_text()
        for name,section in [('starts','starts'),('tables','allCases')]:
            chunk=text.split(' '+name+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0]
            must(re.findall(r'\d+',chunk)==re.findall(r'\d+',str(d[section])),(lang,name))
    starts=d['starts']
    must(all(any((color&m) in (0,m) for m,*_ in starts) for color in range(1024)),'first test')
    for m,a,v,e in starts:
        must(sorted(v)==list(range(5)) and sorted(e)==list(range(10)),'rename')
        must(all(tuple(sorted((v[x],v[y])))==edges[e[j]] for j,(x,y) in enumerate(edges)),'incidence')
        must(m==sum(1<<e[j] for j in range(10)if a>>j&1),'mask')
    must({a for a,_ in d['allCases']}=={a for _,a,_,_ in starts},'opening masks')
    count=0
    for a,ls in d['allCases']:
        must({(k,l)for k,l,_ in ls}=={(1,1),(1,2),(2,1),(2,2),(2,3)},'repetitions')
        for k,l,ts in ls:
            count+=len(ts)
            masks=[]
            for t in ts:
                rows=[deck[i] for i in t]
                ms=[]
                for j in [0,2,4]:
                    x,y=rows[j:j+2]
                    must(x[0]!=y[0] and x[1]==y[1] and (a>>x[2])&1 and (a>>y[2])&1,'whole row and first answer')
                    must(y[l+1]==rows[(j+2)%6][l+1],'triangle')
                    ms.append((1<<x[k+1])|(1<<y[k+1]))
                masks.append(ms)
            must(all(any(all((c&m) in (0,m)for m in ms) for ms in masks)for c in range(1024)),'second test')
    return len(starts),count

def output(pools):
    out=[]
    for u,ts in pools.items():
        for c,rs in ts:
            for x in permutations(rs):
                g,bits,path=talk(ts,x)
                must(g==c,(u,c,x,g))
                out.append(' '.join(map(str,[u,c,*x,g,bits,path]))+'\n')
    return ''.join(out).encode()

def main():
    pools=ledger()
    keys=[(u,c) for u,ts in pools.items() for c,_ in ts]
    must(Counter(map(len,pools.values()))=={1:16,5:16},'multiplicity')
    for folder,ext in [('lean','.lean'),('rocq','.v')]:
        text=(ROOT/folder/('Candidates'+ext)).read_text()
        block=text.split(' quartets :',1)[1].split(']',1)[0]
        must([(int(u),int(c)) for u,c in re.findall(r'\((\d+),(\d+)\)',block)]==keys,folder)
    for u,ts in pools.items():
        if len(ts)==1: continue
        images=Counter(tuple(i for i,(_,rows) in enumerate(ts) if x in rows)
                       for x in set(x for _,xs in ts for x in xs))
        must(images==Counter(combinations(range(5),2)),'edge incidence')
    openings,triangles=barriers()
    raw=output(pools)
    must(len(raw.splitlines())==2304 and raw.count(b'ABCDCD')==1920,'seatings')
    seen={}
    for x in raw.decode().splitlines():
        u,c,*_,g,bits,order=x.split()
        must(seen.setdefault((u,bits),c)==c,'ambiguous code')
    must(Counter(k for (k,v) in seen if v!='-')==Counter({str(u):48 for u,t in pools.items() if len(t)==5}),'48 words')
    print('PASS',openings,'first-test masks and',triangles,'triangles, all 1024 binary tests per cover.')
    print('PASS 96 quartets and all 2304 seatings. Each ambiguous pool uses 48 different six-bit replies.')
    print('Output SHA-256',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
