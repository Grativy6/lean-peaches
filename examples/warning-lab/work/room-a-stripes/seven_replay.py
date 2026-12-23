"""Independent arithmetic for SEVEN.md. Lift a polynomial with odd
derivative, feed the bits one by one and carry multiplication by 15.
Compare all position masks, then check the original finite sums at 1653.
"""
from hashlib import sha256
from pathlib import Path
import json,sys
import half_seven

HERE = Path(__file__).resolve().parent
R = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT = R/'seven-replay.json'
PRIMARY = R/'seven-bits.json'
HEIGHT = 4_194_304
LIMIT = 24


def demand(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def lift(n):
    # a=1+4s, (449a²+15)/8 = 58+449s+898s².
    # Newton on s with a simultaneous inverse derivative.
    s,v,p = 0,1,1
    while p<n-3:
        p = min(2*p,n-3)
        mask = (1 << p)-1
        f = (58+s*(449+898*s)) & mask
        s = (s-v*f) & mask
        v = (v*(2-((v*(449+1796*s)) & mask))) & mask
    a = 1+4*s
    demand((449*a*a+15) & ((1 << n)-1)==0,'polynomial')
    return a


def stream(y,n):
    tape=y.to_bytes((n+7)//8+4,'little')
    carry,count = 0,[0]*(LIMIT+1)
    markers=[bytearray((HEIGHT+7)//8) for _ in count]
    start=[None]*len(count)
    small,far = [],[]
    target = 0
    for k in range(LIMIT+1):
        if (201601*target-339113)%(1 << (k+1)):
            target += 1 << k
    for j in range(HEIGHT-1):
        at = j//8
        bit = j%8
        digit = (tape[at] >> bit)&1
        if j>=26 and not carry and digit:
            # Here carry=floor(15*(y mod 2^j)/2^j), so 15*u<2^j.
            segment = int.from_bytes(tape[at:at+4],'little') >> bit
            diff = (segment ^ target)&((1 << (LIMIT+1))-1)
            demand(diff, 'test limit insufficient')
            first = (diff & -diff).bit_length()-1
            m = j+2
            for e in range(first):
                count[e] += 1
                markers[e][at] |= 1 << bit
                if start[e] is None:
                    start[e] = m
            if m<=511 or m==1045:
                u = int.from_bytes(tape[:at+1],'little') % 2**j
                small.append([m,str(u),first])
            if first>16:
                offset = bytearray(tape[:(j+7)//8])
                if bit:
                    offset[-1] &= (1 << bit)-1
                far.append([m,first,sha256(offset).hexdigest()])
        carry = (carry+15*digit)//2
    rows=[[e,count[e],start[e],sha256(markers[e]).hexdigest()] for e in range(LIMIT+1)]
    return rows,small,far


def replay():
    n = HEIGHT+LIMIT
    a = lift(n)
    pos,P,big = stream(a,n)
    neg,Q,more = stream(2**n-a,n)
    base=json.loads(PRIMARY.read_bytes())
    demand(pos==base['positive'] and neg==base['negative'],'mask mismatch')
    # The uppermost bit of a root is free. No tested position uses it.
    hashes=[sha256(x.to_bytes((n+7)//8,'little')).hexdigest() for x in (a,a+2**(n-1))]
    demand(base['rootDigest'] in hashes,'lift')
    check=sorted([[m,1,e,h] for m,e,h in big]+[[m,-1,e,h] for m,e,h in more])
    demand(check==[[r['m'],r['sign'],r['firstFailure'],r['offsetDigest']] for r in base['through16']],
           'large offsets')
    short=R/'half-extra.json'
    old=R/'half-seven.json'
    expected=sorted([m,u,e] for m,b,i,w,u,e,_ in json.loads(short.read_bytes())['cases']
                    if b==1 and i==7 and w==1)
    last=json.loads(old.read_bytes())['rows'][-1]
    demand(last['m']==1045,'control width')
    expected.append([1045,last['offset'],last['extra']])
    demand(sorted(P+Q)==expected,'short moment controls')
    case = half_seven.one(1653)
    offset=sha256(int(case['offset']).to_bytes((1651+7)//8,'little')).hexdigest()
    demand([1653,-1,case['extra'],offset]==check[0],'original sums')
    inputs=[Path(__file__),PRIMARY,short,old]+[HERE/f for f in
           ('half_seven.py','half_search.py','half_extra.py','half_verify.py','band_verify.py')]
    return dict(scope='Sample 7, second start, every width 28 through 4194304. One full multiplier at 1653.',
        masks=2*(LIMIT+1), earlyCases=len(expected), longest=max(e for _,_,e,_ in check),
        examples=check,fullCase=case,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in inputs})


if __name__=='__main__':
    report=replay()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(report,indent=2)+'\n')
    elif not sys.argv[1:]:
        demand(json.loads(OUT.read_bytes())==report,'changed')
    else:
        demand(sys.argv[1:]==['--probe'],'usage')
    print(report['masks'],report['earlyCases'],report['longest'],report['fullCase']['achieved'])
