"""Independent lower-bound check using survivor counts and linear differences.
Python 3.10+. No compiled extensions. Give a Rust output file to compare lists.
"""
from itertools import combinations, product
from math import gcd
from pathlib import Path
from collections import Counter,defaultdict
import argparse,json

TYPES='ABC'
PERM=(1,2,0,5,4,6,3)

def files():
    # Directly omit the classified pair. No dependence on the Rust generator.
    for label,low in zip(TYPES,(1,16,32)):
        row=sorted(set(range(66))-{low,65-low})
        for n in range(4):
            for i in range(65-n if n else 1):
                kept=row[:i]+row[i+n:]
                bins=Counter(z%7 for z in kept)
                yield label,n,tuple(bins[j] for j in range(7))

def conflicts(length):
    groups=defaultdict(set)
    for name,n,row in files():
        groups[name].add(row)
    terms=[set() for _ in range(7)]
    for i,j in combinations(TYPES,2):
        for a,b in product(groups[i],groups[j]):
            if length and sum(a)!=sum(b):continue
            diff=tuple(a[k]-b[k] for k in PERM)
            last=max(k for k,c in enumerate(diff) if c)
            sign=1 if diff[last]>0 else -1
            terms[last].add(tuple(c*sign for c in diff[:last+1]))
    return [sorted(t,key=lambda a:(a[-1],sum(map(abs,a)))) for t in terms]

def search(q,length,terms):
    # With the number of survivors supplied, subtract the same weight
    # from all seven coordinates. Restore all q such shifts at the end.
    units=[u for u in range(q) if gcd(u,q)==1]
    def canonical(a,b):return all((a,b)<=(a*u%q,b*u%q)for u in units)
    masks=[[sum(1<<v for v in range(q) if (b+c*v)%q)
            for b in range(q)]for c in range(6)]
    all_bits=(1<<q)-1
    winning=set()
    def walk(row):
        t=len(row)
        if t==7:
            for u in units:
                for delta in range(q if length else 1):
                    w=[0]*7
                    for i,z in zip(PERM,row):w[i]=(z*u+delta)%q
                    winning.add(tuple(w))
            return
        mask=all_bits
        for term in terms[t]:
            b=sum(x*y for x,y in zip(term,row))%q
            mask &= masks[term[-1]][b]
            if not mask:return
        while mask:
            bit=mask&-mask
            mask-=bit
            walk(row+(bit.bit_length()-1,))
    for a,b in product(range(1 if length else q),range(q)):
        if not canonical(a,b):continue
        if any((c*a)%q==0 for c, in terms[0]):continue
        if any((c*a+d*b)%q==0 for c,d in terms[1]):continue
        walk((a,b))
    return winning

def direct(w,q,tag):
    seen={}
    for i,n,hist in files():
        v=sum(x*y for x,y in zip(w,hist))%q
        if seen.setdefault((v,tag(n)),i)!=i:return False
    return True

def read_rust(path):
    found={}
    for line in path.read_text().splitlines():
        parts=line.split(maxsplit=3)
        if parts[0]=='rule':
            _,mode,q,values=parts
            found[mode,int(q)][1].add(tuple(json.loads(values)))
        elif parts[0] in ('known','alone'):
            mode,q,space,count,nodes=line.split(maxsplit=4)
            key=mode,int(q)
            assert key not in found
            skipped=sum(c*int(q)**(6-i) for i,c in enumerate(json.loads(nodes)))
            assert int(space)==int(q)**7==skipped+int(count)
            found[key]=[int(count),set()]
        else:raise ValueError('Run search.rs without timing information in the file.')
    return found

def run(rust=None):
    other=read_rust(rust) if rust else None
    checked=0
    for length,limit in ((False,26),(True,21)):
        terms=conflicts(length)
        print('Equal loss counts only' if length else 'Unreported loss count',
              'constraints by depth',list(map(len,terms)),flush=True)
        for q in range(1,limit+1):
            good=search(q,length,terms)
            if other is not None:
                assert other['known' if length else 'alone',q]==[len(good),good]
            checked+=1
            if good:
                print('modulus',q,'solutions',len(good),flush=True)
            expected=160 if length and q==20 else 24 if not length and q==26 else 0
            assert len(good)==expected
            if length and q==20:
                possible=Counter()
                for w in good:
                    assert direct(w,q,lambda n:n)
                    for key in range(0,16,2):
                        if direct(w,q,lambda n:(key>>n)&1):possible[key]+=1
                print('One-bit rules with tag(0) = 0',dict(possible))
                assert possible=={8:8}
            if not length:
                assert all(direct(w,q,lambda n:0) for w in good)
    assert checked==47
    if other is not None:assert len(other)==checked
    print('Compared all 47 searches with Rust.' if other is not None else '47 searches complete.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rust-output',type=Path)
    a=p.parse_args()
    run(a.rust_output)
