"""Check the file boundary and two different histories of a saved record."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from collections import Counter
from copy import deepcopy
import json,sys
here=Path(__file__).resolve().parent

def need(cond,what):
    if not cond:raise ValueError(what)
def encode(obj):
    return json.dumps(obj,separators=(',',':')).encode()
def check(tmp,value,status,expected):
    tmp.write_bytes(value if type(value)==bytes else encode(value))
    r=run([sys.executable,'-B',str(here/'scope.py'),str(tmp)],capture_output=True,timeout=15)
    need(r.returncode==status and not r.stderr,(expected,r.stderr,r.stdout[:100]))
    result=json.loads(r.stdout)
    need(result['status']==expected,(status,result))
    if expected=='invalid':need(set(result)=={'status','reason'} and result['reason'],'reason')
    return result
def cls(i):return 0 if i<15 or i>27 else i-14
def audit(sheet,a):
    for key in ['good','bad']:
        if key not in a:continue
        v=a[key]
        need(len(v)==43 and all(b in (0,1) for b in v),'bad orientation')
        need(all(v[i]^v[j]==b for i,j,b in sheet['links']),'violated report')
        def mark(i,b):return sheet['pairs'][i][v[i]^b]
        issues={(i,j,b,mark(i,b))for b in range(2)for i in range(43)for j in range(i+1,43)
                if cls(i)!=cls(j)and mark(i,b)==mark(j,b)}
        if key=='good':need(not issues,'hidden collision')
        else:
            c=a['collision']
            need((*c['cuts'],c['state'],c['mark'])in issues,'unconfirmed witness')
    if 'cycle'in a:
        parity=0
        degree=Counter()
        for item in a['cycle']:
            i,j,b=item['edge']
            if item['source']=='observation':need(item['edge']in sheet['links'],'missing report')
            else:
                need(item['source']=='separation'and cls(i)!=cls(j),'same class')
                need(any(x==y and (1^u^t)==b for u,x in enumerate(sheet['pairs'][i])
                         for t,y in enumerate(sheet['pairs'][j])),'unsupported edge')
            degree.update((i,j))
            parity^=b
        need(parity==1 and not any(x%2 for x in degree.values()),'cycle')
def examples():
    base=json.loads((here/'examples/miss-15.json').read_bytes())
    with TemporaryDirectory()as t:
        p=Path(t)/'evidence.json'
        for name,status,kind,adm,ok in [('quiet',1,'open',2**43,128),('miss-15',1,'open',256,128),
            ('all-same',0,'clear',128,128),('wrong-15',1,'broken',128,0),
            ('contradiction',3,'inconsistent',0,0),('detour',0,'clear',64,64),('wide',0,'clear',2**43,2**43)]:
            data=json.loads((here/'examples'/(name+'.json')).read_bytes())
            a=check(p,data,status,kind)
            need((a['assignments'],a['qualifying'])==(adm,ok),name)
            audit(data,a)
        for links,status,k in [([[26,15,0]],0,'clear'),([[15,26,1]],1,'broken'),
              ([[15,26,0],[26,15,1]],3,'inconsistent'),([[0,0,1]],3,'inconsistent'),
              ([[0,0,0]],1,'open'),([base['links'][0]]*100,1,'open')]:
            data=deepcopy(base)
            data['links'].extend(links)
            a=check(p,data,status,k)
            audit(data,a)
            if k=='open':need((a['assignments'],a['qualifying'])==(256,128),'duplicate credit')
        malformed=[b'{',b'\xff',b'{"format":"old",'+encode(base)[1:],b' '*65537,[],{},dict(base,extra=0),
                   dict(base,format='switch-scope/2'),dict(base,pairs=base['pairs'][1:]),
                   dict(base,links=[[0,1,1]]*4097)]
        for v in [[1],[True,0],[1.0,2],[1,-1],[1,32],['0',0]]:
            malformed.append(dict(base,pairs=[v]+base['pairs'][1:]))
        for link in [[0,1],[0,43,0],[-1,5,1],[4,5,True],[5,6,1.0],[4,5,2]]:
            malformed.append(dict(base,links=[link]))
        for m in malformed:check(p,m,2,'invalid')
    print('PASS 7 saved cases, 6 changes including duplicates and contradictions,',len(malformed),'malformed inputs')
if __name__=='__main__':examples()
