"""Check a joint request against its own time, identity and comparison policy."""
from contrast import *
import re,sys,argparse
sys.path.insert(0,str(kit/'the-lost-slip'))
from lostmail import compare_report
curves={'early':EARLY,'late':LATE,'mixed':RIVAL}
epoch=59419113615
den=10**11
editions=read(here/'inventory.json')['conflicts']
def sign(z):return (z>0)-(z<0)
def box(d,x,y):
    s=10**(6-d)
    return [(2*x-1)*s,(2*x+1)*s,(2*y-1)*s,(2*y+1)*s]
def merge(a,b):
    return [max(a[0],b[0]),min(a[1],b[1]),max(a[2],b[2]),min(a[3],b[3])]
def check_signs(c,b):
    # Minimum at upper left and maximum at lower right, by the strict partials.
    l,r,u,v=b
    need(l<=r and u<=v,'empty intersection')
    a,h,t,d,e,_=c
    for x in [l,r]:
        for y in [u,v]:
            need(2*a*x+h*y+d*G>0 and h*x+2*t*y+e*G<0,'monotonicity')
    left=value(c,l,v);right=value(c,r,u)
    return dict(box=b,minimum=str(left),maximum=str(right),meets=left<=0<=right)
def simultaneous(time,candidate,rule):
    need(type(time)is int and epoch-500000<=time<=epoch+500000,'use a tick in the indicated neighborhood')
    need(type(candidate)is str and candidate in curves,'unknown ellipse')
    need(type(rule)is str and rule in ['five','six','separate','same'],'unknown policy')
    X,Y,D=raw(time,den)
    need(D>0 and value(H,X,Y,D)==0,'parent')
    printed=[];cells=[]
    for n in [5,6]:
        need(all(abs(2*(z*10**n-inside(z,D,n)*D))<D for z in [X,Y]),'ambiguous rounding at this tick')
        p=[inside(z,D,n)for z in (X,Y)]
        printed.append(p)
        cells.append(box(n,*p))
    joint=merge(*cells)
    need(joint[0]*D<=G*X<=joint[1]*D and joint[2]*D<=G*Y<=joint[3]*D,'lost parent')
    a,b,c=[check_signs(curves[candidate],r)for r in (*cells,joint)]
    choice=dict(five=a['meets'],six=b['meets'],separate=a['meets']and b['meets'],same=c['meets'])[rule]
    return dict(format='one-witness/1',tick=time,scale=den,curve=candidate,rule=rule,places=[5,6],
        prints=printed,grid=G,five=a,six=b,intersection=c,allowed=choice)
def select(mask):
    need(type(mask)is int and 0<=mask<16384,'use an integer from 0 through 16383')
    show=sum(1<<(i*2+j)for i,p in enumerate(editions)for j,u in enumerate(p)if digits(u)<7)
    bad=[k+1 for k in range(7)if (mask>>(2*k))&3==3]
    return dict(format='crossings/1',grid=G,curve='early',requested=mask,cuts=editions,decimal=show,
       missing=14-mask.bit_count(),allPrints=show&mask==show,conflicts=bad,allowed=not bad)
def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('case',choices=['ticket','cuts'])
    p.add_argument('fields',nargs='+');p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        need(len(a.fields)==(3 if a.case=='ticket'else 1),'wrong number of arguments')
        n,*rest=a.fields
        need(re.fullmatch(r'0|[1-9][0-9]{0,10}',n),'nonnegative integer expected')
        out=simultaneous(int(n),*rest)if a.case=='ticket'else select(int(n))
        if a.compare:compare_report(a.compare,out)
    except (OSError,ValueError,RecursionError)as e:
        print(json.dumps(dict(error=str(e))));sys.exit(2)
    print(json.dumps(out,indent=2));sys.exit(0 if out['allowed']else 1)
if __name__=='__main__':run()
