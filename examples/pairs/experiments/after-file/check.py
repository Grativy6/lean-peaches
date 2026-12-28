"""Work backwards from damaged files. Partition explicit candidate tuples by their replies."""
import sys,hashlib
from functools import cache
from itertools import combinations,product
from math import comb
from pathlib import Path
K=Path(__file__).resolve().parent
sys.path.insert(0,str(K.parent))
from compare import run
assert hashlib.sha256((K/'LastThree.terms').read_bytes()).hexdigest()=='3a7518ea2987d35d6500dadb89c39ea881130f63cd6ff5f12335e9ee3477ad07'
# Finite cross-check, through the known last exceptional row only.
cases=sorted((n,k) for k in range(2,10) for n in range(k+1,91)
             if sum(comb(n,i)for i in range(k+1)).bit_count()==1)
V=tuple(n for n,k in cases)
labels=dict(cases)
assert len(labels)==len(cases)==10
pos=range(7)
bits={x:format(x,'07b')[::-1] for x in V}
pairs=list(combinations(pos,2))
def number(pool):return sum(1<<V.index(x)for x in pool)
def pool(m):return tuple(x for i,x in enumerate(V)if m>>i&1)
def unpack(s):
    return tuple(x for x in V if sum(a!=b and a!='?' for a,b in zip(s[::-1],bits[x]))<=1)
@cache
def groups(xs,which):
    parts={}
    for x in xs:parts.setdefault(tuple(bits[x][i] for i in which),[]).append(x)
    return tuple(map(tuple,parts.values()))
@cache
def flat(xs,row):
    for d in range(5):
        for q in combinations(pos,d):
            if all(len(set(x if row else labels[x] for x in z))==1 for z in groups(xs,q)):
                return d
    raise AssertionError(xs)
@cache
def adaptive(xs,row):
    if not flat(xs,row):return 0
    return 1+min(max(adaptive(z,row)for z in g)
                 for i in pos if len(g:=groups(xs,(i,)))==2)
def openings(xs,row,questions,price,budget):
    return sum(1<<p for p,q in enumerate(questions)
               if all(price(z,row)<=budget for z in groups(xs,q)))
@cache
def rates(xs,row):
    a=tuple((i,) for i in pos)
    return (number(xs),flat(xs,row),adaptive(xs,row),
            openings(xs,row,a,flat,2),openings(xs,row,pairs,flat,1),
            openings(xs,row,a,adaptive,2))
def build():
    for r in (0,1):
        for m in range(1024):yield (1,r,m,0,*rates(pool(m),r))
        for digits in product('01?',repeat=7):
            fid=int(''.join(digits).replace('?','2'),3)
            gaps=digits.count('?')
            damage={x:sum(a!='?' and a!=b for a,b in zip(digits,reversed(bits[x]))) for x in V}
            for t in range(8-gaps):
                xs=tuple(x for x in V if damage[x]<=t)
                yield (0,r,fid,t,*rates(xs,r))

def text(fid):
    return ''.join('01?'[fid//3**i%3]for i in reversed(pos))
# Decoding cards read left to right in binary order, starting with reply 000.
cards=[(1,3,(2,2,4,2),(17,5,9,13,7,19,11,15)),
       (1,2,(3,3,3,4),(17,9,5,13,19,11,7,23)),
       (1,3,(2,2,4,2),(17,5,9,13,7,23,11,15)),
       (3,4,(1,2,2,0),(5,7,19,23,11,15,90,0))]
def route(xs):
    if 90 in xs:return 3
    if 23 not in xs:return 0
    if 15 not in xs:return 1
    if 19 not in xs:return 2
    return 3
def read(card,x):
    i,j,nextq,table=cards[card]
    opening=2*(x>>i&1)+(x>>j&1)
    ticket=2*opening+(x>>nextq[opening]&1)
    return ticket,table[ticket]
def control(rows):
    assert len(rows)==26834 and cards[0][:3]==cards[2][:3]
    core=[(text(f),m,b,a,u,w,h)for k,r,f,t,m,b,a,u,w,h in rows
          if not k and r and t==1 and m and text(f).count('?')<=1]
    assert len(core)==302 and len({x[1]for x in core})==67
    assert [x[0]for x in core if not x[4]]==['0000?11']
    assert sum(x[2]>3 for x in core)==4 and all(x[5]for x in core)
    paths=0
    for f,m,b,a,u,w,h in core:
        xs=pool(m)
        assert unpack(f)==xs
        tag=route(xs)
        for x in xs:
            paths+=1
            assert read(tag,x)[1]==x
        assert max((x^y).bit_count()for x in xs for y in xs)<=3
    a,b,c,d=[unpack(x)for x in ('000?011','00101?1','000?111','0000?11')]
    assert list(map(route,(a,b,c,d)))==[0,1,2,3]
    for x,y in combinations((a,b,c,d),2):
        assert not rates(tuple(sorted(set(x+y))),1)[4]
        if x!=a:assert not rates(x,1)[4]&rates(y,1)[4]
    assert (read(0,19),read(2,23))==((5,19),(5,23))
    assert 15 in d and 23 in d and read(3,15)==(5,15) and read(3,23)==(3,23)
    swapped=(15&~24)|((15&8)<<1)|((15&16)>>1)
    assert swapped==23 and read(3,swapped)[1]==23
    print('PASS 302 possible files, 67 survivor sets,',paths,'source/file pairs, four plans')
    print('CONTROL A and C both send 101 on their own original, one means 19 and the other 23.')
    print('CONTROL Reversing trusted leads 3 and 4 on true 15 makes D name the still possible 23.')
    for r in (1,0):
        for e in (0,1,2):
            z=[(text(f),m,b,a,u,w,h)for k,s,f,t,m,b,a,u,w,h in rows if not k and r==s
               and t==1 and m and text(f).count('?')<=e]
            print('row' if r else 'limit','blanks <=',e,'files',len(z),'worst batch / adaptive',
                  max(x[2]for x in z),max(x[3]for x in z),'failures 1+2 / 2+1 / 1+1+1',
                  *(sum(not x[j]for x in z)for j in (4,5,6)))
    print('2 blanks on rows, need three rounds or more',
          [text(f)for k,r,f,t,m,b,a,u,w,h in rows if not k and r and t==1 and m and text(f).count('?')==2 and not w])
    print('2 blanks on rows, need more than three replies',
          [text(f)for k,r,f,t,m,b,a,u,w,h in rows if not k and r and t==1 and m and text(f).count('?')==2 and not h])
card=dict(run='Gen 1 · 053 · Two, then one',date='27 Dec 2026',
 question='Does switching the order of the two trusted batches change which row we can name?',
 scope='Ten warning rows. Seven binary positions. One silent error and one visible blank at most in the main problem. Also compare all files, budgets, subsets and two targets.',
 python='Reconstruct rows and limits through 90 by exact binomial sums. Filter by a received file. Group tuples by common replies and search for a decision tree.',
 rust='Start at each given row. Generate all honest, flipped and missing positions. Use pair differences to score batches and a bottom-up table of smaller sets for adaptive costs.',
 shared='Same numbered bits, same classification as a premise, one fixed true row. Fresh replies are reliable. Both use the same optimization objectives and the same output encoding.',
 finding='Only 0000?11 out of 302 attainable files defeats one then two. All 302 allow two then one. Three instructions with a returning reader, four with a solo decoder.',
 breakdown='24,786 file, target and budget cases plus 2,048 arbitrary subset and target cases. Every case includes three masks of viable openings.',
 limits='Finite comparison. Lean and Rocq prove the main schedule and message bounds. Reversing physical leads 3 and 4 can fool every desk on the same input.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,4)
