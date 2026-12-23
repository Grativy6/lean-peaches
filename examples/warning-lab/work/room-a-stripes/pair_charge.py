"""Finite comparisons for the pair budget. None of these small windows
is presumed to meet the eventual precision conditions. An older run-family
witness outside the window supplies a positive control in each parity.
"""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
from repeat_check import walk,require
import run_family

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'pair-charge.json'
DISKS=HERE/'disks.cpp'


def outside():
    seeds=json.loads((R/'run-family.json').read_bytes())['data']
    rows=[]
    for m in range(1,7):
        for b in [0,1]:
            address=(1<<(m+2))+2
            ref=next(r for r in seeds if (r['address'],r['parity'])==(address,b))
            case=run_family.classify(m+3,m+2,b)
            require(case==ref and case['readings'][0],'witness')
            k=case['base']
            t,low=divmod(k,1<<m)
            require(low==b and t%2==1 and t>1<<(m//3),'scope')
            rows.append([m,b,str(k),str(t),address,case['depth']])
    return rows


def capture(path):
    run(['g++','-std=c++20','-O3',str(DISKS),'-o',str(path)],check=True,timeout=90)
    anchors=[0,1,14,27,29,59,78,6063,6075,6094]
    old=json.loads((R/'repeat-check.json').read_bytes())
    # Use the existing complete walks for base zero on their full range.
    cache={0:[0,0,0,0,[]]}
    for group in old['zero']:
        for row in group['values']:cache[row[0]]=row
    fresh=0
    def get(k):
        nonlocal fresh
        if k not in cache:
            cache[k]=walk(path,k,k)[0]
            fresh+=1
        return cache[k]
    table=[]
    for b in anchors:
        base=get(b)
        windows=[]
        for m in range(1,15):
            samples=[]
            for t in range(1,(1<<(m//3))+1):
                k=b+(t<<m)
                cur=get(k)
                require(cur[1]%2==base[1]%2,('observed parity',b,m,t))
                if b<2:require(cur[1]==0,('small base',b,m,t))
                samples.append([t,cur[1],cur[4]])
            windows.append(samples)
        table.append(dict(b=b,initial=base[1],drops=base[4],windows=windows))
    require(get(59)[1]==0 and get(27)[1]==2 and get(14286)[1]==2 and get(6094)[1]==0,'examples')
    for block in old['blocks']:
        for row in block['shifts']:
            for rec in row['values']:
                if rec[0] in cache:require(cache[rec[0]]==rec,'previous count')
    controls=outside()
    for _,_,k,_,a,d in controls:
        k=int(k)
        if k<1000000:
            require([a,d,2] in get(k)[4],('control',k,a,d))
    checks=0
    changes=[]
    for block in table:
        up=down=moved=same=0
        for window in block['windows']:
            for t,h,drops in window:
                checks+=1
                if h>block['initial']:up+=1
                elif h<block['initial']:down+=1
                elif drops!=block['drops']:moved+=1
                else:same+=1
        changes.append([block['b'],up,down,moved,same])
    hashfiles=[Path(__file__),HERE/'repeat_check.py',DISKS,HERE/'run_family.py',HERE/'run_rows.py',
               HERE/'parity.py',HERE/'parity_check.py',R/'repeat-check.json',R/'run-family.json']
    raw=json.dumps(sorted(cache.values()),separators=(',',':')).encode()
    return dict(scope='Early finite tests. Outside controls identify one loss site and do not bound the total.',
                checks=checks,newWalks=fresh,distinctInputs=len(cache),walkDigest=sha256(raw).hexdigest(),
                columns=['b','more missing','fewer missing','moved only','same losses'],changes=changes,
                controlColumns=['m','b','k','t','address','depth'],controls=controls,table=table,
                sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest() for f in hashfiles})


if __name__=='__main__':
    with TemporaryDirectory(prefix='charge-',dir=R) as d:
        data=capture(Path(d)/'count')
    require(json.loads(json.dumps(data))==data,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(data,separators=(',',':'))+'\n')
    elif not sys.argv[1:]:require(json.loads(OUT.read_bytes())==data,'record changed')
    else:require(sys.argv[1:]==['--probe'],'usage')
    print(data['checks'],data['distinctInputs'],data['newWalks'],data['changes'])
