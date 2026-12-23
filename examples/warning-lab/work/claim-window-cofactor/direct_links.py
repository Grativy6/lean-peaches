"""Count every residue in each period using the ordinary binomial formula."""
from math import comb,isqrt
from pathlib import Path
import json
root=Path(__file__).resolve().parent
table=json.loads((root/'links.json').read_text())
def need(test,tag):
    if not test:raise ValueError(tag)
m=17;rows=0
for item in table:
    a,t,q,holes=(item[k] for k in ['a','t','q','holes'])
    need(m==a and all(q%d for d in range(2,isqrt(q)+1)),(m,q))
    need([pow(2,a*i,q) for i in range(t)]==[1]+holes and pow(2,a*t,q)==1,q)
    values={sum(comb(n,j) for j in range(17))%q for n in range(q)}
    need(not values.intersection(holes) and 1 in values,q)
    print(f'PASS {a} times {t} gives {a*t}, modulus {q}, {len(values)} distinct answers, rules out {holes}')
    m*=t;rows+=q
need(m==14688==17*32*27 and rows>0,m)
need(all(pow(2,m,w['q'])==1 for w in table),'endpoint')
print('PASS',rows,'direct binomial rows and the surviving remainder at all six levels')
