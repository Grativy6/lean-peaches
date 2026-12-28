"""Read winning fives, enumerate teams and test the question each observer could answer."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations
from operator import and_, or_
from pathlib import Path
import csv, hashlib, json, re

ROOT = Path(__file__).resolve().parent
E = json.loads((ROOT / 'examples/evidence.json').read_bytes())
W = E['winners']
B = [r['mask'] for r in E['rivals']]
TAGS = (0, 1, 2, 0, 3, 0, 4, 5, 1, 6, 7)
CLIQUE = (1, 2, 3, 5, 7, 8, 10, 11)

def must(ok, reason):
    if not ok:
        raise ValueError(reason)

def bits(mask):
    return [1 << i for i in range(11) if (mask >> i) & 1]

def label(mask):
    return mask.bit_length()

def families():
    pools = defaultdict(list)
    for group in combinations(bits(2047), 8):
        u = sum(group)
        wins = [w for w in W if w & u == w]
        if not wins:
            continue
        # Every winning five must need each private label.
        for petal in combinations(bits(reduce(and_, wins)), 4):
            c = u ^ sum(petal)
            rows = [c | p for p in petal]
            pools[u].append((c, rows))
    return {u:sorted(v) for u,v in sorted(pools.items())}

def records():
    links = set()
    seen = Counter()
    output = []
    for u, group in families().items():
        n = len(group)
        seen[n] += 1
        base = reduce(and_, (c for c,_ in group))
        codes = set()
        marks = []
        for rank,(c,rows) in enumerate(group):
            mark = c ^ base
            must(mark.bit_count() == (n == 5), 'tip')
            spot = label(mark)
            tag = TAGS[spot-1] if spot else 0
            must(tag not in codes,'tag collision')
            codes.add(tag)
            marks.append(spot)
            for a,b,h,k in permutations(rows):
                must(a & b == c and a|b|h|k == u,'order')
            for x in rows:
                possible = [v for v,ys in group if x in ys]
                must(len(possible) == (2 if n == 5 else 1), 'known row')
                ask, reply = 0,0
                if n == 5:
                    q = min(v ^ base for v in possible)
                    ask = label(q)
                    reply = int(bool(c & q))
                    must(all(int(bool(r & q)) == reply for r in rows if r != x), 'honest reply')
                    must([v for v in possible if bool(v & q)==reply] == [c], 'decode')
                output.append((u,c,x,n,rank,spot,tag,ask,reply))
        links.update(combinations(sorted(marks), 2))
    must(seen == {1:16,5:16},'pool split')
    must(set(combinations(CLIQUE,2)) <= links,'eight conflicting labels')
    must(len(output) == 384 and len(set(output)) == 384,'observers')
    return sorted(output)

def stream():
    return ''.join(' '.join(map(str,row))+'\n' for row in records()).encode()

def main():
    must(len(W)==52 and len(B)==31,'catalog sizes')
    for m in range(2048):
        must(any(m&w==w for w in W) != any(m&b==m for b in B),('classification',m))
    keys=[(u,c) for u,g in families().items() for c,_ in g]
    for folder,ext in [('lean','.lean'),('rocq','.v')]:
        text=(ROOT/folder/('Candidates'+ext)).read_text()
        block=text.split(' quartets :',1)[1].split(']',1)[0]
        must([(int(u),int(c)) for u,c in re.findall(r'\((\d+),(\d+)\)',block)]==keys,folder)
    with (ROOT/'examples/teams.csv').open() as src:
        old=[(int(t['union_mask']),list(map(int,t['design_masks'].split()))) for t in
             csv.DictReader(src) if t['observers']=='4']
    must(old==[(u,r) for u,g in families().items() for _,r in g],'previous study')
    out=records()
    must(len(keys)==96 and sum(x[3]==5 for x in out)==320,'counts')
    must(out[0]==(447,43,47,5,0,1,0,1,1),'row 47 example')
    print('PASS 2048 pools classified, 96 quartets from 32 pools match both rosters and the earlier CSV.')
    print('PASS 2304 seating orders, 384 one-row records, 960 second-observer replies in five-way pools.')
    print('PASS 28 competing pairs among the eight labels. Constant tags work in every pool.')
    print('Output',hashlib.sha256(stream()).hexdigest())

if __name__=='__main__':
    main()
