from reader import inspect,strict,need,load
from pathlib import Path
from copy import deepcopy
root=Path(__file__).resolve().parent
def reject(f,msg):
    try:f()
    except ValueError as e:
        need(msg in str(e),str(e));print('REJECT',e);return
    raise AssertionError('accepted edit')
for m in [3,1000,10000]:
    read=lambda key:load(root/'examples'/f'{key}-{m}.json')
    q,a,b,c=map(read,['question','occupied','count','directions'])
    for r in (a,b,c):print(inspect(r['question'],r))
    print(inspect(q,c))
    reject(lambda:inspect(q,b),'different question')
    reject(lambda:inspect(q,a),'different question')
    if m==10000:
        need(a['first']==b['first']and c['first']!=a['first'],'orientation changes the pair')
        print('At 10000 the count and occupied pairs agree. Shape moves the first repeat.')
    if m==3:
        need(a['first']==b['first']==c['first'],'three-way match control')
        print('First pair, spoke, gap and representatives all coincide. The contract still differs.')
    lie=deepcopy(c);lie['first']['gap']+=1
    reject(lambda:inspect(q,lie),'arithmetic')
    reject(lambda:inspect(q,dict(c,unique=c['unique']+1)),'arithmetic')
    reject(lambda:inspect(dict(q,scale=True),c),'scale')
    reject(lambda:inspect(dict(q,start=0),c),'limits')
    reject(lambda:inspect(dict(q,filter='occupied'),c),'convention')
    reject(lambda:inspect(dict(q,authority=True),c),'fields')
reject(lambda:strict(b'{"a":1,"a":1}'),'duplicate')
reject(lambda:strict(b' '*2049),'length')
print('PASS twelve comparisons against their own or retained question and 26 negative controls.')
