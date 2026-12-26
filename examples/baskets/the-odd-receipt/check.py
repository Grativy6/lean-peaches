"""Compare a literal label ledger, Rust decoders and the matching test."""
from itertools import product,islice
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess
from survey import options

def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/partner.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('partner.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

def encode(plan,public):
    return ('public' if public else 'private')+' '+str(len(plan))+' '+render(plan)

def render(rows):
    return ' '.join(','.join(map(str,row)) for row in rows)

def direct(plan,public):
    # Use pairs of indices, with no assumption that an alternative has a mirror.
    signals={}
    for i,choices in enumerate(plan):
        for s,mask in enumerate(choices):
            pairs=frozenset(frozenset([i,j]) for j in range(len(plan)) if (mask>>j)&1)
            signals[i,s]=(pairs,s if public else None)
    pool={}
    for (i,s),key in signals.items():
        pool.setdefault(key,set()).add(i)
    return [[sum(1<<j for j in pool[signals[i,k]]) for k in range(len(row))]
            for i,row in enumerate(plan)]

def largest(n):return n if n%2==0 else n-3

def block(n,s):
    return [[1<<(i^1) if i<s else 0] for i in range(n)]

def ring(n):
    return [[1<<((i+1)%n),1<<((i-1)%n)] for i in range(n)]

def matches(n,packet):
    # Equivalent matching characterization on arbitrary deterministic sets.
    if packet.count(())==1:return False
    for i,r in enumerate(packet):
        if len(r)>1:return False
        if r and packet[(r[0]^(1<<i)).bit_length()-1]!=r:return False
    return True

def exhaustive(exes,n):
    lookups=[options(n,i) for i in range(n)]
    bits=[{o:str(sum(p^(1<<i) for p in o)) for o in choices}
          for i,choices in enumerate(lookups)]
    nums=[str(x) for x in range(1<<n)]
    lens=Counter()
    total=0
    it=product(*lookups)
    while batch:=list(islice(it,8192)):
        expected=[]
        queries=[]
        for masks in batch:
            args=' '.join(bits[i][p] for i,p in enumerate(masks))
            queries.append(f'private {n} '+args)
            ids={}
            for i,t in enumerate(masks):ids[t]=ids.get(t,0)|(1<<i)
            expected.append(' '.join(nums[ids[t]] for t in masks))
            hidden=all(x.bit_count()>1 for x in ids.values())
            check(matches(n,masks)==hidden,'matching characterization')
            if hidden:lens[sum(map(len,masks))]+=1
        total+=len(batch)
        for exe in exes:
            output=call(exe,queries)
            if output!=expected:
                j=next(i for i,x in enumerate(output) if x!=expected[i])
                raise ValueError((queries[j],output[j],expected[j]))
    check(total==1<<(n*(n-1)),'exhaustion')
    check(set(lens)==set(range(0,n+1,2))-{n-1},'spectrum')
    print('PASS',n,'receipts,',total,'selectors per build. Anonymous counts by total saved',
          sorted(lens.items()),flush=True)
    return total

def examples():
    fixtures={}
    def add(plan,public=False):
        msg=encode(plan,public)
        classes=direct(plan,public)
        fixtures[msg]=render(classes)
        return classes
    for n in range(3,65):
        for s in range(0,n+1,2):
            p=block(n,s)
            x=add(p)
            check((n-s!=1)==all(r[0].bit_count()>=2 for r in x),'odd singleton')
        for public in (False,True):
            rows=add(ring(n),public)
            for i,line in enumerate(rows):
                check(line==[(1<<i)|(0 if public else b) for b in ring(n)[i]],'direction')
        all_neighbors=[[(2**n-1)^(1<<i)] for i in range(n)]
        check(all(r==[1<<i] for i,r in enumerate(add(all_neighbors))),'all pairs')
    # Two private histories of the same index still count once.
    check(add([[2,2],[0],[0]])==[[1,1],[6],[6]],'duplicate draw')
    add([[0,0],[0],[0,0,0]],True)
    add([[0,2,2],[1,0],[0,1]],False)
    add([[0]*64,[0],[0]])
    malformed=['','3 0 0 0','unknown 3 0 0 0','private 0','private 2 0 0',
               'private 65 '+' '.join(['0']*65),'public 3 0 0 0 0','public 3 0 0',
               'public 3 0 2 0','private 3 8 0 0','private 3 -1 0 0','private 3 02 0 0',
               'private 3 2, 0 0','private 3 , 0 0','private 3 18446744073709551616 0 0',
               'private 3 '+','.join(['0']*65)+' 0 0','private 3 ０ 0 0']
    for msg in malformed:fixtures[msg]='invalid'
    return fixtures

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),x) for x in (0,3)]
        extra=examples()
        for exe in exes:
            check(call(exe,list(extra))==list(extra.values()),'extended examples')
        print('PASS',len(extra),'extra cases including',list(extra.values()).count('invalid'),
              'rejections. Block and ring families verified through 64 distinct inputs.')
        for p in [block(5,4),block(5,2),ring(5)]:
            for pub in ([False,True] if p==ring(5) else [False]):
                msg=encode(p,pub)
                print('Example',msg,'=>',extra[msg])
        total=sum(exhaustive(exes,n) for n in range(3,6))
        print('PASS',total,'deterministic selectors per build.')
        print('17 named indices, optimal deterministic total saved',largest(17),
              'and hidden direction can save one in every packet.')
