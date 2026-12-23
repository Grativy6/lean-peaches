"""Certificate controls for SPACING.md, with a different square lift.

No Lean proofs or proof exports are used for the arithmetic. Only the
integer coverage proposal is read from BandControl.lean.
"""
from pathlib import Path
from hashlib import sha256
import json, re, sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE/'BandControl.lean'
OUT = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes/spacing-check.json'
A, D = 16368508691, 45045
DEPTH, STOP = 8388608, 12000000


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def lift(k):
    # Keep a root x, 1 mod 4, and the inverse r of A*x at one less bit.
    # The derivative is 2*A*x. A correction divisible by 2^(h-1)
    # leaves its square divisible by 2^(2h-2).
    h, x, r = 3, 1, 3
    turns = 0
    while True:
        mask = (1<<h)-1
        q = A*x*x+D
        require(x%4==1 and (q & mask)==0, ('root',h))
        if h>=k:
            return x, turns
        require((A*x*r & (mask>>1))==1, ('inverse',h))
        h = min(2*h-2,k)
        x = (x-(q>>1)*r) & ((1<<h)-1)
        if h<k:
            r = (r*(2-A*x*r)) & ((1<<(h-1))-1)
        turns += 1


def band(m):
    p = m.bit_length()-1
    return min(m-58,(2*m+7*p+17)//3), m-p


def parse():
    src = SOURCE.read_text()
    rows = re.findall(r'\((\d+),(\d+)\)',src.split('def route :')[1].split('def disjointWidths')[0])
    marks = [(int(b),int(j)) for b,j in rows]
    apart = [int(x) for x in re.findall(r'\d+',src.split('def disjointWidths')[1].split('theorem')[0])]
    require(len(marks)==len(apart)==32 and marks[-1][0]==STOP,'inventory')
    return marks, apart


def run():
    marks, apart = parse()
    x, steps = lift(DEPTH)
    raw = x.to_bytes(DEPTH//8,'little')
    rows, positions, witnesses = [], set(), []
    a, old = 64, 0
    for (b,j), m in zip(marks,apart):
        low, high = band(b)[0], band(a)[1]
        require(a<=b and low<=j and j+2<=high and j+3<=DEPTH, ('fit',a,b,j))
        bits = x>>j & 3
        require(bits in (1,2), ('transition',j))
        # Independent sign check at precisely the (j+2)-bit cutoff.
        r = x & ((1<<(j+2))-1)
        require((1<<j)<r<3*(1<<j),('interior',j))
        left, right = band(m)
        require(64<=m<=STOP and old<=left<right,('disjoint',m))
        old = right
        rows.append([a,b,j,bits&1,low,high,m,left,right])
        positions.update((j,j+1))
        a = b+1
    require(a==STOP+1 and len(positions)==64,'coverage')
    for m in apart:
        lo,hi = band(m)
        pair = sorted(j for j in positions if lo<=j<hi)
        require(len(pair)==2 and {x>>j&1 for j in pair}=={0,1},('forced',m))
        for j in pair:
            keep = {x>>k&1 for k in positions if k!=j and lo<=k<hi}
            require(len(keep)==1 and (x>>j&1) not in keep, ('drop',m,j))
            witnesses.append([j,m])
    require(len({j for j,m in witnesses})==64,'deletion inventory')
    # Show why solving only three low bits at x=1 would be inadequate.
    require((A+D)%8==0 and (A+D)%16!=0,'low precision control')
    return dict(scope='Two reflected offsets per width. No enumeration of polynomial roots.',
                precision=DEPTH,last=STOP,liftSteps=steps,rootLE=sha256(raw).hexdigest(),
                columns=['from','to','j','bitAtJ','latestLow','earliestHigh',
                         'separateWidth','separateLow','separateHigh'],
                rows=rows,removals=witnesses,certifiedWidths=STOP-28+1,
                sha256={str(p.relative_to(HERE.parents[1])):sha256(p.read_bytes()).hexdigest()
                        for p in (SOURCE,Path(__file__))})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==result,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['certifiedWidths'],'widths,',len(result['rows']),'pairs,',
          len(result['removals']),'removals,',result['liftSteps'],'updates')
    print(result['rootLE'])
