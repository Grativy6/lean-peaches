"""Audit the previously unswept interval 512 through 1045.
Default both directions. 'front' or 'back' prints one independent transcript.
Use the pinned 23 December search routines, with an exact high-sample cut.
"""
from hashlib import sha256
from collections import Counter
from time import monotonic
import sys,json
import half_verify as back
import half_search as front
import half_extra as extra


def check(ok, error):
    if not ok:
        raise ArithmeticError(error)


def coefficients(p,start,stop,mode):
    # Any omitted i has 2^i >= (i+1)*2^(m-1) using i+1 <= 2^(p+1).
    end=min(2**(p+1),stop+p)
    if mode=='front':
        it=zip(front.prices(p,0),front.prices(p,1),strict=True)
        for (i,s,a),(j,r,b) in it:
            if i>=end:break
            check((i,s)==(j,r),'column misalignment')
            yield i,s,(a,b)
    else:
        for i,s,a,b in back.prices(p):
            if i>=end:break
            yield i,s,(a,b)


def root(C,w,n,mode):
    if mode=='front':
        return front.root(C,w,n)
    x=back.roots(C,w,n)
    if x is None:return
    v,r,d=x
    return v<<r,d+1-r


def audit(p,first,last,mode,progress=False):
    check(2**p<=first<=last<2**(p+1),'width')
    prices,short,whole=[],[],[]
    total=soluble=0
    for i,s,terms in coefficients(p,first,last,mode):
        if progress and i%128 == 0: print('At',mode,p,i,len(short),len(whole),file=sys.stderr,flush=True)
        for b,term in enumerate(terms):
            S=1+b*i
            odd=S >> front.order(S)
            div=(1<<i)-S
            h=last-s
            mod=1<<h
            check(term.denominator%2==1,'coefficient')
            c=term.numerator*pow(term.denominator,-1,mod)%mod
            prices.append([p,b,i,c])
            for w in range(1,1<<(s-1)):
                total+=1
                if (S*w<<h)<=div:continue
                out=root(term,w,h,mode)
                if out is None:continue
                x,lost=out
                soluble+=1
                check((c*x*x-w)%mod==0,'lift')
                for m in range(last,first-1,-1):
                    n=m-s
                    money=S*w<<n
                    if money<=div:break
                    step=1<<(n-lost)
                    z=x & (step-1)
                    check(0<z<step and 2*z!=step,'two signs')
                    if mode=='front':
                        cap=(money-1)//div
                        starts,period=(z,step-z),step
                    else:
                        # All four odd-root classes before the step is repeated.
                        cap=None
                        starts,period=(z,step-z,step+z,step*2-z),step*2
                    for init in starts:
                        u=init
                        while (u<=cap if cap is not None else u*div<money):
                            check((c*u*u-w)%(1<<n)==0,'square at width')
                            short.append((m,b,i,w,u))
                            if u%odd==0:
                                t=(w<<n)+u
                                k=(t<<m)+b
                                jump,rem=divmod(u<<(m+i),S)
                                a=i+jump
                                check(0<u and rem==0 and (2**(p+3)-2)<a<=k and
                                      (u<<i)<S*t and t<=2**(m-1),'integer address')
                                check(t//(1<<n)==w and 2*u<1<<n,'quotient')
                                if mode=='front':
                                    cost=front.moment(m,k,a,i)
                                    e=0
                                    if cost is None:
                                        e,cost=extra.extend(m,b,i,w,u)
                                else:
                                    for e in range(m+1):
                                        cost=back.backwards(k,a,m,e)
                                        if cost is not None:break
                                    else:e=None
                                if e is not None:check(cost<2*m+e,'insufficient')
                                whole.append((m,b,i,w,u,e,cost))
                            u+=period
    check(len(prices)==2*(min(2**(p+1),last+p)-4),'price count')
    check(len(set(item[:4] for item in whole))==len(whole),'duplicated address')
    check(len(set(short))==len(short),'repeated short offset')
    stamps=lambda xs:sha256(json.dumps(sorted(xs),separators=(',',':')).encode()).hexdigest()
    bins=Counter(x[-2] for x in whole)
    worst=max((e for e in bins if e is not None),default=0)
    return dict(m=[first,last],coefficientCount=len(prices),testedLabels=total,
                solubleAndInRange=soluble,short=len(short),whole=len(whole),
                priceHash=stamps(prices),offsetHash=stamps(short),testHash=stamps(whole),
                survivors=[sum(1 for x in whole if x[-2] is None or x[-2]>e) for e in range(worst+1)],
                toughest=[x for x in sorted(whole) if x[-2] is None or x[-2]>=5])


def run(mode):
    result=[]
    for q in [(9,512,1023),(10,1024,1045)]:
        now=monotonic()
        rec=audit(*q,mode,True)
        print('Done',mode,q,round(monotonic()-now,2),'s',rec['survivors'],file=sys.stderr,flush=True)
        result.append(rec)
    return result


if __name__=='__main__':
    if sys.argv[1:] in (['front'],['back']):
        print(json.dumps(run(sys.argv[1]),indent=2))
    elif not sys.argv[1:]:
        x=run('front')
        y=run('back')
        check(x==y,'Independent calculations differ')
        print(json.dumps(x,indent=2))
    else:raise ValueError('use front, back, or neither')
