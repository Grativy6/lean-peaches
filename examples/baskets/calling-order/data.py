"""Check the finite obstruction by direct coloring and replay the five fixed slots."""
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
    if len(ts)==1:return ts[0][0],'-','-'
    replies=[int(xs[0] in members) for _,members in ts[:4]]
    options=[entry for entry,yes in zip(ts,replies) if yes]
    if len(options)==1:options.append(ts[4])
    must(len(options)==2,'pair shape')
    bit=int(xs[1] in options[0][1])
    return options[1-bit][0],''.join(map(str,replies+[bit])),'AAAAB'

def canon(word):
    return tuple(list(dict.fromkeys(word)).index(w) for w in word)
def all_colors(blocks):
    # Directly test every 10-bit coloring on the rows.
    return all(any((q&m)==m or (q&m)==0 for m in blocks) for q in range(1024))

def barriers():
    d=json.loads((ROOT/'examples/barriers.json').read_text())
    deck=d['scenes']
    edges=list(combinations(range(5),2))
    star=[[i for i,e in enumerate(edges) if v in e]for v in range(5)]
    must(deck==[[v,*p] for v in range(5) for p in permutations(star[v])],'deck')
    # Match literal data used by the two proof assistants.
    for name,ext in [('lean','.lean'),('rocq','.v')]:
        src=(ROOT/name/('Atlas'+ext)).read_text()
        for key,values in [('routes',d['routes']),('twice',d['openings'][0]),('distinct',d['openings'][1])]:
            txt=src.split(' '+key+' :',1)[1].split(':=',1)[1].split('\n\n',1)[0]
            must(re.findall(r'\d+',txt)==re.findall(r'\d+',str(values)),(key,name))
    patterns={}
    sizes=Counter()
    for kind,bs in enumerate(d['openings']):
        must(all_colors([m for m,*_ in bs]),'uncovered first question')
        for m,a,v,e in bs:
            must(sorted(v)==list(range(5)) and sorted(e)==list(range(10)),'renaming')
            must(all(tuple(sorted((v[x],v[y])))==edges[e[i]]for i,(x,y) in enumerate(edges)),'endpoints')
            must(sum(1<<e[j] for j in range(10) if a>>j&1)==m,'color support')
    for j,k,l,walls in d['routes']:
        key=(0,j,k,l)
        must(key==canon(key) and key not in patterns,'schedule')
        patterns[key]=True
        must(set(a for _,a,*_ in d['openings'][j])==set(a for a,_ in walls),'wall coverage')
        for a,ls in walls:
            sizes[0]+=1
            must(all_colors([b for b,_ in ls]),'second question')
            for b,ts in ls:
                sizes[1]+=1
                must(all_colors([t[0] for t in ts]),'third question')
                for m,x,y,z in ts:
                    sizes[2]+=1
                    for w in (x,y,z):
                        h,*rows=deck[w]
                        must(a>>rows[0]&1 and b>>rows[j]&1 and m>>rows[k]&1,'prefix')
                    must(deck[x][0]!=deck[y][0] and (deck[x][1+l]==deck[y][1+l] or
                         deck[z][0] not in (deck[x][0],deck[y][0])),'no terminal collision')
    words=list(product('ABCD',repeat=4))
    must(set(patterns)=={canon(word) for word in words},'all seat schedules')
    return words,sizes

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
    words,levels=barriers()
    raw=output(pools)
    must(len(raw.splitlines())==2304 and raw.count(b'AAAAB')==1920,'seatings')
    must('447 46 47 62 174 302 46 11000 AAAAB\n'.encode() in raw,'calibration')
    print('PASS',len(words),'schedules and 15 seat patterns. Obstruction levels',levels[0],levels[1],levels[2])
    print('PASS all 1024 colorings per cover, terminal conflicts, both formal atlases and all five-way pools.')
    print('PASS 384 unique-pool seatings use zero, 1920 five-way seatings use AAAAB.')
    print('Output SHA-256',hashlib.sha256(raw).hexdigest())

if __name__=='__main__':main()
