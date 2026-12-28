"""Generate strict sign strips for the first ellipse, isolating seven exceptional rows."""
from grid import *
import sys
sys.path.insert(0,str(kit/'same-point'))
import data as guide
guide.E=EARLY
need(guide.H==H and guide.GRID==G,'wrong parent')
edges=[
 (1688103492,-173230345),(1688120942,-173223200),(1688163849,-173205632),
 (1688170209,-173203028),(1688179031,-173199416),(1689405784,-172697444),
 (1690054737,-172432140)]
low=-173241304
high=-172337450
def bands():
    a=low
    for b in [j-1 for _,j in edges]+[high]:
        yield a,b
        a=b+2
def basecase(l,h):
    i,j=root(l),root(h)
    if l+1==h and guide.check(G,l,h,j-i,1,i-(j-i)*l):return l,h,j-i,1,i-(j-i)*l
    return guide.pick(G,l,h)
def search(l,last):
    while l<last:
        good=None
        for end in (l+1,l+2,l+3,l+5,l+8,l+17,l+64,l+256,l+1024,l+4096,l+16384):
            end=min(end,last)
            if end+1==last:end=last
            candidate=basecase(l,end)
            if candidate is None:break
            good=candidate
            if end==last:break
        need(good is not None,(l,last))
        lo=good[1]
        while lo+1<end:
            mid=(lo+end)//2
            if mid+1==last:mid-=1
            if mid<=lo:break
            q=basecase(l,mid)
            if q is None:end=mid
            else:good=q;lo=mid
        need(good[1]<=last and good[1]!=last-1 and guide.check(G,*good),good)
        yield good
        l=good[1]+1
    need(l==last+1,l)
def partition():
    for left,last in bands():
        yield from search(left,last)
if __name__=='__main__':
    print('first,last,a,m,b')
    for t in partition():print(*t,sep=',')
