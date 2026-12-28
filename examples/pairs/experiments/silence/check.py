"""Actual subsets and reply sets. Search the small games before consulting
the symbolic price. Each bit in a survivor mask names A, B or C in order."""
from collections import Counter
from itertools import combinations_with_replacement
from functools import cache
from compare import run,stream

def data(e):
    m=2**e
    common=[1<<j for j in range(e)]
    return ([2,3]+[1<<j for j in range(2,e+2)],common+[m+1,2*m+1],common+[m,2*m+2])

def readings(weights):
    a={0:0}
    for x in weights:
        b={i+x:c+1 for i,c in a.items()}
        assert a.keys().isdisjoint(b.keys())
        a.update(b)
    return a


def actual(e):
    table=[readings(w)for w in data(e)]
    return [tuple(source.get(t,-1)for source in table)for t in range(4*2**e+2)]

def messages(row,r):
    out=[0]*(max(row)+r+1)
    for i,count in enumerate(row):
        if count>=0:
            for seen in range(max(0,count-r),count+r+1):out[seen]|=1<<i
    return out

def signature(row,r):
    blank=sum(1<<j for j,v in enumerate(row)if v<0)
    return blank,tuple(sorted(set(messages(row,r))-{0}))

def hit(key,pair):
    return all(v&pair!=pair for v in key[1])

def charges(sigs):
    ans=[]
    for pair in (3,5,6):
        sums=[0,0,0]
        for key in sigs:
            if hit(key,pair):
                for j in range(3):
                    sums[j]+=int(bool(pair>>j&1 and not(key[0]>>j&1)))
        ans.append(max(sums))
    return ans

def groups(sigs):
    order=[[],[],[],[]]
    absent=[[],[],[]]
    for t,key in enumerate(sigs):
        if key[0]:absent[key[0].bit_length()-1].append(t)
        sides=tuple(pair for pair in (3,5,6)if hit(key,pair))
        if len(sides)==3:order[0].append(t)
        elif not key[0] and len(sides)==2:
            order[(sides[0]&sides[1]).bit_length()].append(t)
    assert all(len(z)==2 for z in absent)
    order[0].sort(key=lambda t:(not sigs[t][0],t))
    return order,absent

def plan(parts,K,repeat):
    (f,a,b,c),holes=parts
    if not f:
        if repeat:return [holes[0][0]]*K+[holes[1][0]]*K
        return holes[0][:K]+holes[1][:K]if K<=2 else None
    if repeat:return [f[1]]*K
    if K<=len(f):return f[:K]
    z=K-len(f)
    # Choose the shortest balanced supplement by trying all affordable
    # numbers of C probes, rather than substituting the optimum directly.
    best=None
    for y in range(min(z,len(c))+1):
        x=max(z-y,(z+1)//2)
        if x<=min(len(a),len(b)):
            cost=2*x+y
            if best is None or cost<best[0]:best=(cost,x,y)
    if best is None:return None
    _,x,y=best
    return f+c[:y]+a[:x]+b[:x]

def minimax(sigs,L,repeat):
    counts=Counter(sigs)
    live=[key for key in counts if 7 not in key[1]]
    K=L+1
    available=tuple(2*K if repeat else counts[key]for key in live)
    if not repeat and min(charges(sigs))<K:return (-1,-1)
    best=None
    for length in range(K,2*K+1):
        for chosen in combinations_with_replacement(range(len(live)),length):
            if any(num>available[i]for i,num in Counter(chosen).items()):continue
            if min(charges([live[j]for j in chosen]))>=K:
                best=length;break
        if best is not None:break
    assert best is not None
    @cache
    def wins(left,state,h):
        if sum(v>=0 for v in state)<=1:return True
        if not h:return False
        for i,(free,masks)in enumerate(live):
            if not left[i]:continue
            rest=left[:i]+(left[i]-1,)+left[i+1:]
            blank=tuple(max(-1,s-int(not(free>>j&1)))for j,s in enumerate(state))
            if not wins(rest,blank,h-1):continue
            if all(wins(rest,tuple(s if v>>j&1 else -1 for j,s in enumerate(state)),h-1)
                for v in masks):return True
        return False
    adaptive=next(b for b in range(best+1)if wins(available,(L,L,L),b))
    return best,adaptive

scenes=[(3,2,1,0),(3,1,1,0),(3,1,2,1),(5,1,3,0),(3,0,6,0),(2,1,2,1)]
def walk(case,e,r,L,reuse,live):
    rows=actual(e)
    sigs=[signature(t,r)for t in rows]
    order=plan(groups(sigs),L+1,reuse)
    def visit(state,remaining,code,depth):
        possible=sum(1<<j for j,x in enumerate(state)if x>=0)
        if possible.bit_count()==1:
            yield 3,case,live,depth,code,-1,*state
            return
        idx=0
        if live and possible.bit_count()==2:
            idx=next(i for i,t in enumerate(remaining) if hit(sigs[t],possible))
        target=remaining[idx]
        yield 3,case,live,depth,code,target,*state
        rest=remaining[:idx]+remaining[idx+1:]
        answers=[-1]+[v for v,k in enumerate(messages(rows[target],r))if k&possible]
        for reply in answers:
            child=[]
            for s,cnt in zip(state,rows[target]):
                if s<0:child.append(-1)
                elif reply<0:child.append(s-int(cnt>=0))
                else:child.append(s if cnt>=0 and abs(reply-cnt)<=r else -1)
            if max(child)>=0:yield from visit(tuple(child),rest,code*32+reply+1,depth+1)
    yield from visit((L,L,L),order,0,0)

def build():
    for e in range(2,12):
        rows=actual(e)
        for r in range(7):
            sigs=[]
            for t,row in enumerate(rows):
                key=signature(row,r);sigs.append(key)
                yield 0,e,r,t,0,*row,key[0],sum(1<<x for x in key[1])
            parts=groups(sigs)
            (f,a,b,c),holes=parts
            budget=min(charges(sigs))
            assert len(a)==len(b) and len(c)<=len(a) or not f
            assert budget==(len(f)+len(a)+len(c) if f else 2)
            for L in sorted({*range(7),budget-1,budget,budget+1}):
                for fresh in range(2):
                    p=plan(parts,L+1,fresh)
                    if p is None:
                        assert not fresh and L>=budget
                        fixed=live=-1;moment=0
                    else:
                        assert fresh or len(p)==len(set(p))
                        assert min(charges([sigs[t] for t in p]))>=L+1
                        fixed=len(p)
                        if not f:
                            assert fixed==2*(L+1)
                        elif fresh:assert fixed==L+1
                        else:
                            assert fixed>=L+1
                            assert 2*fixed>=3*(L+1)-len(f)
                            assert fixed>=2*(L+1)-len(f)-len(c)
                        live=L+1+int(fixed>L+1)
                        moment=sum((i+1)*(t+1)for i,t in enumerate(p))
                    yield 1,e,r,L,fresh,len(f),len(a),len(c),budget,fixed,live,moment
                    if e<=7 and r<=4 and L<=3:
                        found=minimax(sigs,L,fresh)
                        assert found==(fixed,live)
                        yield 2,e,r,L,fresh,*found
            if e<=7 and r<=4:
                left=right=0
                for t,(a,_,c) in enumerate(rows):
                    shared=[y for y,mask in enumerate(messages(rows[t],r)) if mask&5==5]
                    shown=shared[0] if shared else -1
                    if shown<0:left+=int(a>=0);right+=int(c>=0)
                    yield 4,e,r,t,0,shown,left,right
                assert max(left,right)==budget
    for case,example in enumerate(scenes):
        for live in range(2):yield from walk(case,*example,live)

def control(rows):
    counts=Counter(x[0]for x in rows)
    print('PASS row types',sorted(counts.items()))
    assert counts[2]==240
    results={r[1:5]:r[5:]for r in rows if r[0]==2}
    assert results[3,2,1,0]==(4,3)
    assert results[3,1,2,0]==(-1,-1) and results[3,1,2,1]==(3,3)
    assert results[5,1,3,0]==(6,5)
    print('PASS all 240 independent game searches and both capacity boundaries through e=11')
    for k,e in enumerate(scenes):
        depth=[]
        for live in range(2):
            branch=[r for r in rows if r[:3]==(3,k,live)]
            leaves=[r for r in branch if r[5]<0]
            assert all(sum(i>=0 for i in row[6:])==1 for row in leaves)
            depth.append((len(branch),len(leaves),max(r[3]for r in leaves)))
        print('Game',k,e,'nodes, leaves, depth',depth)
        assert tuple(x[2] for x in depth)=={r[1:5]:r[9:11]for r in rows if r[0]==1}[e]
    print('REJECT treating a lost answer as reliable absence. A and C share the whole 34-target report at e=3 r=1 L=2.')

spec=dict(run='Room A · Gen 1 #073 · When silence has two meanings',date='28 Dec 2026',
 question='How many recipe questions survive miscounts when an impossible recipe and a lost reply give the same blank?',
 scope='Three fixed designs. Radius per surviving count. Losses per transcript. Fresh repeats or one use per target. Input profiles through e=11, direct small game search through e=7.',
 python='Build actual recipe totals and count their weights. Group questions by full response sets, search the small fixed and adaptive games, then branch on every feasible literal reply in six examples.',
 rust='Derive counts by reflected binary codes. Use distance thresholds and the closed price formulas. Traverse the example games by recomputing which stories can pay for each transcript.',
 shared='The same three designs, labeled integer totals, nonnegative replies, independent numerical errors and one loss budget per possible story. Repeated trials are separately chargeable.',
 finding='At five weights, radius two and one loss, a fixed list needs four targets and a tree needs three. At radius one with two losses even all distinct targets can fail. Three fresh readings of 17 succeed.',
 breakdown='Exact target profiles, prices around the supply limit, independent small searches, every reachable example transcript and a whole-list common report at the first failing loss budget.',
 limits='The general reduction to inventory numbers is a paper proof. The formal price theorem checks a supplied inventory and six concrete catalogs. There is no stochastic or permanent failure model.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
