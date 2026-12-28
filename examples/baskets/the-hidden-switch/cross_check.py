"""Construct both schedules, test all single omissions, and cross the hidden-mode wires."""
from transport import here,desk,build,check,sha,visit,need,emit,hashlib,TemporaryDirectory
from scope import cls,CUTS,load
import sys
from itertools import combinations
prior=desk/'price-of-a-call'
sys.path.insert(0,str(prior))
from reader import unpack,valid
def cases(key,split=False):
    obj=load((prior/'examples'/(key+'.json')).read_bytes())
    mask,actual=unpack(obj)
    blocks=[]
    for s,w,r in zip(mask,actual,obj['tests']):
        data=tuple(r['rows'])
        if split:
            # Swap the first two different nonblank rows, leaving the two
            # threshold endpoints unchanged for each of these specific lists.
            i=next(j for j,v in enumerate(data)if v)
            second=data[:i]+(data[i+1],data[i])+data[i+2:]
            from reader import span
            need(span(second)==w,'changed interval')
            blocks.extend([(data,w,{2*k for k in s}),(second,w,{2*k+1 for k in s})])
        else:blocks.append((data,w,{2*k+b for k in s for b in (0,1)}))
    need(len({r for r,w,s in blocks})==len(blocks),'duplicate payload')
    return blocks
def wire(blocks,label):
    return ' '.join(['labelled' if label else'blind',*[
      ','.join(map(str,r))+'/' + ''.join('*' if i in s else '.' for i in range(86))for r,w,s in blocks]])
def summarize(blocks,label):
    needed={(x,y)for x,y in combinations(range(86),2)if cls(x//2)!=cls(y//2) and (not label or x%2==y%2)}
    total=len(needed);calls=0
    for r,w,asked in blocks:
        calls+=len(asked)
        yes={x for x in asked if valid(w,x//2)}
        no=asked-yes
        for x in yes:
            for y in no:needed.discard((min(x,y),max(x,y)))
    lost='-'
    if needed:
        i,j=min(needed)
        lost=f'{i//2},{i%2},{j//2},{j%2}'
        stamps=[cls(v//2)if v not in (i,j) else 14 for v in range(86)]
        # One spare is enough to make a compatible faulty receiver.
        for _,w,asked in blocks:
            seen={}
            for k in asked:
                event=(stamps[k],k%2 if label else 0)
                truth=valid(w,k//2)
                need(seen.setdefault(event,truth)==truth,'bad spare')
        need(cls(i//2)!=cls(j//2) and stamps[i]==stamps[j] and (not label or i%2==j%2),'bad collision')
    return f'{calls} {total} {len(needed)} {lost}'
def main():
    table=[];sums={}
    for key in ['seven','eight']:
        for name,label in [('blind',False),('labelled',True)]:
            blocks=cases(key)
            ans=summarize(blocks,label)
            need(ans.split()[2]=='0','initial suite incomplete')
            table.append((wire(blocks,label),ans));sums[key+'-'+name]=ans
            for t,(data,w,asked)in enumerate(blocks):
                for omit in sorted(asked):
                    fewer=blocks[:t]+[(data,w,asked-{omit})]+blocks[t+1:]
                    r=summarize(fewer,label)
                    need(int(r.split()[2])>0,'one hole survived')
                    table.append((wire(fewer,label),r))
            split=cases(key,True)
            r=summarize(split,label)
            need(int(r.split()[2])==(0 if label else 936),'two different lists')
            table.append((wire(split,label),r));sums[key+'-'+name+'-different']=r
    for err in ['','unknown','blind 0/..','labelled 0/1','blind '+','.join(['0']*42)+'/'+'*'*85]:
        table.append((err,'invalid'))
    q,a=map(list,zip(*table,strict=True));need(len(set(q))==len(q),'query repetition')
    digest=hashlib.sha256();visit(digest,q,a)
    with TemporaryDirectory()as tmp:
        for level in (0,3):check(build(tmp,here/'cross.rs',level),q,a,1)
    emit(dict(b=22,digest=digest.hexdigest(),folder='below-the-roof',requests=len(q),invalid=a.count('invalid'),
        control=dict(index=2,request=q[1],answer=a[1]),summary=sums,levels=[0,3],orders=['forward','reverse'],
        source={p.name:sha(p)for p in [here/'cross.rs',here/'cross_check.py',here/'scope.py',here/'transport.py',
          prior/'examples/eight.json',prior/'examples/seven.json',prior/'reader.py',desk/'where-to-cut/field.py',desk/'one-step-away/readers.py',desk/'quiet-line/compare.py']}),
        'rows22.json')
if __name__=='__main__':main()
