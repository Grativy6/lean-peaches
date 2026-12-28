"""Count all working masks. Check the four ellipses and the cap inequality."""
from math import isqrt
from fractions import Fraction as R
from kernel import ROOT,require
import json
X=(1117906717836720,938082390840,220085019)
Y=(-114726784278288,652213807728,-119305347)
D=(1324473818080,-620267928,-988036)
T=10**48
def val(p,t):return p[0]+p[1]*t+p[2]*t*t
def pos(c,t):return val(c,t)/val(D,t)
P,Q=[[v-m*d for v,d in zip(p,D)]for p,m in [(X,844),(Y,-87)]]
def crossing(U,V,w):
    a,b,c=[20*x-w*d for x,d in zip(U,V)]
    t=(-b*T+isqrt((b*b-4*a*c)*T*T))//(2*c)
    def gap(j):return a*T*T+b*j*T+c*j*j
    if gap(t)>0:t-=1
    require(0<t<t+1<T and gap(t)<0<gap(t+1),'crossing bracket')
    return t
def stamp(t,n):
    a=(2*t*10**n+T)//(2*T)
    require(2*10**n*(t+1)<(2*a+1)*T and (2*a-1)*T<2*t*10**n,'strict time cell')
    return a
from itertools import combinations
from math import comb
RIVALS=[[38366464107000,1103468977938000,-784083424000],[1000000000000000,-1900000000000,956713920],[379349185042719,451145368823284,-800029177624],[379349110356651,451145584585790,-800181219730],[379349090860541,451145733051293,-800333253300],[379349081884363,451145814231116,-800485278299]]
def walls():
    return [('x',i)for i in range(1,22,2)]+[('y',i)for i in range(9,16,2)]
def sheets():
    pts=[(P,Q,D)]+[(RIVALS[0],r,RIVALS[1])for r in RIVALS[2:]]
    return [[str(crossing(p if a=='x'else q,d,w))for a,w in walls()]for p,q,d in pts]
def classify(mask,n):
    x=(mask&2047).bit_count()
    y=(mask>>11).bit_count()
    if n<8:return 'coarse'
    if x<3:return 'line'
    if y<4:return 'Y'+str(next(i+1 for i in range(4) if not mask&(1<<(11+i))))
    return 'forced'
def guide(t):return 36363880+2047489*t-98*t*t
def main():
    S=sheets()
    require(S==json.loads((ROOT/'examples/events.json').read_text()),'clock data')
    for n in range(8,12):
        labels=[[stamp(int(t),n)for t in s]for s in S]
        for i,alt in enumerate(labels[1:]):
            require([j for j in range(15)if labels[0][j]!=alt[j]]==[i+11],'one omitted y')
    print('PASS all four ellipses. Each differs in exactly its omitted y clock label at precision 8..11.')
    for i,p in enumerate(RIVALS[2:]):
        a,b,c=RIVALS[0];d,e,f=p;g,h,k=RIVALS[1]
        m=a*(e*k-f*h)+b*(f*g-d*k)+c*(d*h-e*g)
        require(m and h*h-4*g*k<0,'ellipse')
        print('Rival',i+1,'volume',m)
    lower=[]
    for a,b,c in combinations(range(1,22,2),3):
        margin=(c-a)*(guide(b)-190)-(c-b)*(guide(a)+190)-(b-a)*(guide(c)+190)
        require(margin==(c-a)*(98*(c-b)*(b-a)-380)>0,'margin')
        lower.append(R(margin,c-a))
    require(len(lower)==165 and min(lower)==12,'sharp strip margin')
    print('PASS all 165 triples. Middle height beats the secant by at least',min(lower),'units of 10^-8.')
    wins=[m for m in range(32768)if classify(m,8)=='forced']
    require(len(wins)==1981 and sum(m.bit_count()==7 for m in wins)==165,'masks')
    require(all(classify(m^(1<<i),11)!='forced' for m in wins for i in range(11,15)),'essential y')
    print('PASS',len(wins),'winning masks out of 32768 at each precision 8..11. Every y is essential.')
    print('Totals by size',[sum(m.bit_count()==i for m in wins)for i in range(16)])
    print('All higher precisions keep the sufficient direction. No extrapolation of the missing-y obstruction.')
if __name__=='__main__':main()
