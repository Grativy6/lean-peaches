"""Check every label for four chosen multipliers, including m=1045.
Use two independent label ranges, coefficient rules and moment routines.
Only these four inputs are under test in this file.
"""
from hashlib import sha256
from pathlib import Path
import json,sys
import half_search as direct
import half_extra as forward
import half_verify as other

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes/half-seven.json'


def check(ok,message):
    if not ok:
        raise ArithmeticError(message)


def ranges(m,t):
    # Enumerate all possible w directly by the strict inequalities,
    # without assuming u < 2^(m-s). Separately try the binary quotient.
    top = 1 << m.bit_length()
    by_interval,by_digits = [],[]
    for b in (0,1):
        for i in range(4,top):
            s = i.bit_length()-1
            B = 1 << (m-s)
            S = 1+b*i
            bottom = max(1, (t*((1 << i)-S))//(B << i)+1)
            last = min((1 << (s-1))-1,(t-1)//B)
            for w in range(bottom,last+1):
                by_interval.append((b,i,w,t-B*w))
            w,u = divmod(t,B)
            if 0<w<2**(s-1) and u>0 and (u << i)<S*t:
                by_digits.append((b,i,w,u))
    check(by_interval==by_digits,'binary split')
    return by_interval


def one(m):
    p = m.bit_length()-1
    # At i=7, b=1 and w=1 solve the square using both finite sums.
    approx = {}
    for b in (0,1):
        for i,s,C in direct.prices(p,b):
            if i>9:
                break
            approx[b,i] = C
    for i,s,*terms in other.prices(p):
        if i>9:
            break
        for b,value in enumerate(terms):
            mod = 1 << (2**(p+1)-1-s)
            check(value.numerator*pow(value.denominator,-1,mod)%mod==approx[b,i], 'finite price')
        if i==7:
            x,shift,d = other.roots(terms[1],1,m-2)
    n = m-2
    r,lost = direct.root(approx[1,7],1,n)
    check(shift==d==0 and lost==1, 'unit')
    step = 1 << (n-1)
    x %= step
    u = min(r,step-r)
    check(0<u and 15*u<2**n and u==min(x,step-x), 'short root')
    check((449*u*u+15)%2**n==0,'rational reduction')
    t = 2**n+u
    check(1<=t<=2**(m-1),'multiplier')
    candidates = ranges(m,t)
    routes = []
    for b,i,w,v in candidates:
        s = i.bit_length()-1
        check(v==u and 4<=i<=9, 'fixed sample')
        raw = approx[b,i]*v*v-w
        bits = m-s
        residue = raw % 2**bits
        addr = ((v << (m+i))%(1+b*i)==0)
        routes.append([b,i,w,bits if residue==0 else direct.order(residue),bits,addr])
    open_routes = [row[:3] for row in routes if row[3]==row[4] and row[5]]
    check(open_routes==[[1,7,1]],'remaining label')
    a,k = 7+(u << (m+4)),1+(t << m)
    check(8*(a-7)==u << (m+7) and 2**(p+3)-2<a<=k,'whole')
    e,pay = forward.extend(m,1,7,1,u)
    check(e is not None,'survivor')
    ladder = [other.backwards(k,a,m,j) for j in range(e+1)]
    check(ladder==[None]*e+[pay] and pay==2*m+e-1,'extra terms')
    return dict(m=m,offset=str(u),multiplier=str(t),address=str(a),labels=4*(2**p-1)*(2**p-2)//3,
        squareOrder=direct.order(449*u*u+15),routes=routes,extra=e,achieved=pay,needed=2*m+e)


def report():
    rows = [one(m) for m in (41,79,316,1045)]
    files = [Path(__file__)]+[HERE/f for f in ('half_search.py','half_extra.py','half_verify.py','band_verify.py')]
    return dict(scope='All samples and both starts for each single displayed multiplier. No sweep above 511.',
        routeColumns=['b','i','w','orderCappedAtNeed','need','integral'], rows=rows,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in files})


if __name__=='__main__':
    data=report()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:
        check(json.loads(OUT.read_bytes())==data,'changed')
    else:
        check(sys.argv[1:]==['--probe'],'usage')
    print([(r['m'],r['labels'],len(r['routes']),r['extra'],r['achieved']) for r in data['rows']])
