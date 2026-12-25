"""Finite examples independent of both provers. No third-party packages."""
from itertools import product

def pack(e,x):
    return (e+x)**2+x

def label(record,mode,pear):
    e,x=record
    if mode=='bits': return 1
    if mode=='letter': return x
    if mode=='swap' and pear: x={1:3,3:1}.get(x,x)
    return e,x

def next_name(x): return (x+1)%5

if __name__=='__main__':
    records=list(product((17,18),range(5)))
    print('Two draws with five names each, all candidate middle records allowed.')
    for mode,want in [('bits',(90,0)),('letter',(10,0)),('full',(0,0)),('swap',(4,4))]:
        extra=missed=0
        for p,q in product(records,repeat=2):
            test=label(p,mode,False)==label(q,mode,True)
            extra+=int(test and p!=q)
            missed+=int(not test and p==q)
        assert (extra,missed)==want
        print(f'{mode:8} {100-extra-missed:3}/100 correct, {extra} false matches, {missed} missed')
    count=accepted=0
    for (e,x),(f,y),a,c,d,z in product(records,records,range(5),range(5),range(15,21),range(8)):
        expected=(e==f==d and x==y==z and (a+1)%5==x and (x+1)%5==c)
        offered=(e==d and x==z and pack(d,z)==pack(f,y))
        verdict=(next_name(a)==x and offered and next_name(y)==c)
        assert verdict==expected
        accepted+=int(verdict)
        count+=1
    print(f'{count:,} edge and offer cases. {accepted} accepted. All agree with the shared-chain condition.')
    assert pack(17,1)==325 and pack(18,1)==362 and accepted==10
