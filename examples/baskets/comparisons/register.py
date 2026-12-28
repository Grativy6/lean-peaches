"""Build the finite conflict graph and the two locked plans from the paired headers."""
import json,sys
from names import base,need,graph,get,first
from schedule import assign

def bench(names):
    rivals=graph(names)
    # Use a single real header as a lower-bound witness at each prefix.
    peak={i:max(sum(j<=i for j in owners) for owners in names.values()) for i in range(1,102)}
    plans={}
    for step in [8,34]:
        caps={i:max(2,v+(i==step)) for i,v in peak.items()}
        picked,_=assign(rivals,caps,first)
        need(picked is not None,'no schedule')
        plans[step]=[picked[i]for i in range(1,102)]
        for p in range(7,102):
            row=plans[step][:p]
            need(row[:7]==list(first.values()),'wrong baseline')
            need(max(row)+1==len(set(row))==peak[p]+(step==p),'budget mismatch')
            for ids in names.values():
                live=[j for j in ids if j<=p]
                need(len(set(row[j-1] for j in live))==len(live),'ambiguous')
    return dict(first=[1,1,1,0,0,2,0],prior=[[]]+[sorted(j for j in rivals[i]if j<i)for i in range(1,102)],
        early=[0]+plans[8],later=[0]+plans[34],desk=names['DeskLaw'],exact=names['ExactLaw'],
        floors=[peak[p] for p in range(7,102)])

def literal(value,lean):
    return str(value).replace(' ','') if lean else str(value).replace(', ',';')
def code(data,lean):
    lines=[] if lean else ['From Stdlib Require Import List.','Import ListNotations.']
    for key in ('prior','desk','exact','early','later','first'):
        ty=('List Nat' if lean else 'list nat')
        if key=='prior':ty=('List ('if lean else 'list (')+ty+')'
        lines.append(('def ' if lean else 'Definition ')+{'first':'first7','exact':'exactGroup'}.get(key,key)+' : '+ty+' :=\n  '+literal(data[key],lean)+('' if lean else '.'))
    return '\n'.join(lines)+'\n'
def fixed(target,text):
    if '--seed' in sys.argv and not target.exists():
        with target.open('x',encoding='utf8')as f:f.write(text)
    need(target.read_text(encoding='utf8')==text,str(target))
def main():
    names=get()
    data=bench(names)
    need(sum(map(len,names.values()))==2251 and len(names)==1778,'register drift')
    need(sum(map(len,data['prior']))==968,'graph mismatch')
    for lean,suffix in [(True,'lean'),(False,'v')]:
        fixed(base/('HeaderData.'+suffix),code(data,lean))
    fixed(base/'plan.json',json.dumps(data,indent=1)+'\n')
    print('Checked',len(names),'short names from',sum(map(len,names.values())),'primary headers.')
    print('968 edges. Both plans preserve the early seven.')
    for k in ('early','later'):print(k,*data[k][1:])
    print('When the floor rises',[(i,v)for i,v in enumerate(data['floors'],7)if i==7 or data['floors'][i-8]!=v])
    print('Peak',names['ExactLaw'])
if __name__=='__main__':main()
