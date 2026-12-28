"""Pilot for recovering the number of minimum cards from just the second envelope."""
from math import gcd
from collections import Counter
from check import catalog,observed,explicit
from verify import require

def recover_scale(b):
    g=gcd(*b)
    top=max(b)
    half=(top==g or b.count(top-g)==b.count(top))
    require(not half or g%2==0,'nonintegral half')
    return g//2 if half else g

if __name__=='__main__':
    types=Counter();direct=0
    for t in catalog(45):
        m,(_,b)=observed(t)
        h=max(b);g=gcd(*b)
        why='single value' if h==g else 'equal' if b.count(h)==b.count(h-g) else 'twice' if b.count(h-g)==2*b.count(h) else 'empty' if h-g not in b else 'other'
        require(why!='other' and recover_scale(b)==m,(t,b,m))
        types[why]+=1
        if sum(t)<=23:
            (num,(_,sample)),hits=explicit(t)
            require(recover_scale(sample)==num,'direct')
            direct+=1
    print('PASS just the second envelope,',types.total(),'factor multisets to 45 drawers')
    print('PASS',direct,'also taken from direct stacks through 23 drawers')
    print('Bin immediately below the peak on the gcd grid',dict(sorted(types.items())))
    for t in [(2,3,3,3,6),(3,3,5),(3,3,7),(3,3,31)]:
        m,(_,b)=observed(t)
        g=gcd(*b);h=max(b)
        print(t,'gcd',g,'peak',h,'hits',b.count(h),'one down',b.count(h-g),'M',recover_scale(b))
