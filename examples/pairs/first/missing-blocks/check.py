"""Recompute the digit tests, witnesses and finite receipts.
Python 3.11+, standard library. Use finite/replay.py and finite/extension.py
for the two longer independent censuses.
"""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json

HERE=Path(__file__).resolve().parent
DATA=HERE/'finite'


def passes(m,q,r,t,s):
    if t<=0 or t>1<<(m-q+1) or t%(1<<r):
        return False
    w,u=divmod(t,1<<(m-s))
    return (q+2*r<=s<m.bit_length() and w>0 and w%(1<<(2*r))==0 and
            0<2*u<1<<(m-s) and u<1<<(m+s-(1<<s)))


def split(m,q,r,t):
    return [(s,t%(1<<(m-s))) for s in range(q,m.bit_length()) if passes(m,q,r,t,s)]


def make(m,r,s,z):
    return (1<<(m-s+2*r))+(1<<(m-z+2*r))+(1<<r)


def gap(r,s,z):
    return s+2+2*r<=z and (1<<s)+2*r<z+s


def distinct(m,q,r,s,z):
    t=make(m,r,s,z)
    return (passes(m,q,r,t,s) and passes(m,q,r,t,z)
            and t%(1<<(m-s))!=t%(1<<(m-z)))


def check():
    tests=wins=0
    for m in [28,29,31,32,36,37,63,64,91,127,128,316,511,512,855,1023,1024,1045,
              4096,8191,8192,32767,32768]:
        p=m.bit_length()-1
        B=1<<(m-p)
        assert B*2==1<<(m-p+1) and (1<<p)<=m<2<<p
        for q in range(2,p+1):
            for r in range(p//2+2):
                exists=False
                for s,z in combinations(range(q,p+1),2):
                    ok=distinct(m,q,r,s,z)
                    tests+=1
                    assert ok==(q+2*r<=s and gap(r,s,z)),(m,q,r,s,z)
                    if ok:
                        wins+=1
                        exists=True
                        t=make(m,r,s,z)
                        assert t%(1<<(r+1))==1<<r
                        assert t>(B<<(2*r)) and t%(1<<(m-z))==1<<r
                        assert t%(1<<(m-s))==(1<<(m-z+2*r))+(1<<r)
                assert exists==(q+4*r+2<=p and (1<<(q+2*r))<p+q)
                if q==2 and r==1:
                    assert exists==(m>=32768)
    print('PASS',tests,'pairs of scales and',wins,'attained pairs at selected widths.')
    assert split(28,2,0,2**26+1)==[(2,1),(3,1),(4,1)]
    assert split(28,2,0,2**26+2**24+1)==[(2,2**24+1),(4,1)]
    assert split(28,2,1,3*2**24+2)==[]
    assert split(28,2,1,4*2**24+2)==[(4,2)]
    assert not distinct(32767,2,1,4,15) and distinct(32768,2,1,4,15)
    print('PASS alias, separate remainder, divisibility and first even controls.')

    for filename,h in json.loads((DATA/'files.json').read_bytes()).items():
        assert sha256((DATA/filename).read_bytes()).hexdigest()==h
    read=lambda name:json.loads((DATA/(name+'.json')).read_bytes())
    assert read('band-verified')['small']==13
    assert read('band-verified')['unmetBits']==[13,14,15]
    half=read('half-verified')
    assert half['stillPossibleAfterE']==[30,16,7,2,1,0]
    x,y=read('extension')
    assert x['m']==[512,1023] and y['m']==[1024,1045]
    assert x['survivors']==[40,23,10,3,1,0] and y['survivors']==[1,1,1,1,1,1,1,0]
    assert x['short']+y['short']==732 and x['whole']+y['whole']==309
    assert [x['toughest'][0][0],y['toughest'][0][0]]==[855,1045]
    for piece in (x,y):
        for m,b,i,w,u,e,n in piece['toughest']:
            assert b==w==1 and i==7 and n<2*m+e
            assert 15*u<2**(m-2) and (449*u*u+15)%2**(m-2)==0
            assert passes(m,2,0,2**(m-2)+u,2)
    end=read('half-seven')['rows'][-1]
    assert (end['m'],int(end['offset']),end['extra'],end['achieved'])==(1045,y['toughest'][0][4],7,2096)
    print('PASS the two extended transcripts match the prior selected case at 1045.')
    print('Finite evidence, all m from 28 through 1045. No surviving candidate.')


if __name__=='__main__':
    check()
