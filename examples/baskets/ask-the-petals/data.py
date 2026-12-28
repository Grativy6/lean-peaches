"""Replay every seat assignment and check all possible first bits on each five-way pool."""
from pathlib import Path
from itertools import permutations, combinations
from collections import Counter, defaultdict
import csv, re, hashlib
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
def markers(raw,ts):
    return ''.join(str(i) for i,(_,xs) in enumerate(ts) if raw in xs)
def talk(ts,xs):
    if len(ts)==1:return ts[0][0],'-','-'
    transcript=[];route=[]
    def ask(seat,yes):
        pair=markers(xs['ABC'.index(seat)],ts)
        answer=pair in yes.split()
        transcript.append('1' if answer else '0');route.append(seat)
        return answer
    first='01 02 03 04 12'
    if ask('A',first):
        if ask('B',first):
            if ask('C','01 02 03 04'): result=0
            else: result=1 if ask('C','13 14') else 2
        elif ask('A','03 04'):result=3 if ask('A','03') else 4
        else:result=1 if ask('B','13 14') else 2
    elif ask('B','03 13 14 23 24'):
        if ask('C','01 02 12'):result=1 if ask('A','13 14') else 2
        else:result=3 if ask('B','03 13 23') else 4
    elif ask('B','01 02 12'):result=1 if ask('A','13 14') else 2
    else:result=3 if ask('A','13 23') else 4
    return ts[result][0],''.join(transcript),''.join(route)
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
    probes=0
    for u,ts in pools.items():
        if len(ts)==1: continue
        edges=sorted(set(x for _,r in ts for x in r))
        must(len(edges)==10 and all(len(markers(x,ts))==2 for x in edges),'ten edges')
        for c,rs in ts:
            for seat in range(4):
                must({p[seat] for p in permutations(rs)}==set(rs),'unrestricted seats')
        # Every seat sees the same possibilities. Test every Boolean function once per pool.
        for mask in range(1024):
            possible=[{(mask>>edges.index(x))&1 for x in rs} for _,rs in ts]
            must(set.intersection(*possible),'root obstruction')
            probes+=1
    raw=output(pools)
    trace=defaultdict(set); length=Counter();answers={}
    for line in raw.decode().splitlines():
        u,c,a,b,h,d,g,w,r=line.split()
        must('D' not in r and len(r)==len(w),'seats')
        length[0 if w=='-' else len(w)]+=1
        trace[u,c].add(w)
        must(answers.setdefault((u,w),c)==c,'same transcript, two outputs')
    for u,ts in pools.items():
        same=[c for c,_ in ts if len(trace[str(u),str(c)])==1]
        must(same==[ts[0][0]],'quiet team')
    must(length=={0:384,3:384,4:1536},'reply count')
    print('PASS 32 pools and 96 teams match both formal rosters. Every row can occupy any seat.')
    print('PASS',probes,'first-bit functions across the 16 ambiguous pools. A reply always preserves all five candidates.')
    print('PASS 2304 seatings, replies',sorted(length.items()),'and zero queries to D.')
    print('Distinct transcripts per team in ambiguous pools',sorted(Counter(len(trace[str(u),str(c)]) for u,ts in pools.items() if len(ts)==5 for c,_ in ts).items()))
    print('Output SHA-256',hashlib.sha256(raw).hexdigest())
if __name__=='__main__':main()
