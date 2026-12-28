"""Exercise the scope, value, and origin rules on the tiny two-path chamber."""
from ticket import *
from copies import outcomes
from itertools import product
from tempfile import TemporaryDirectory
from collections import Counter
def control(sample):
    with TemporaryDirectory()as p:
        f=Path(p)/'record.json'
        def ok(s):
            f.write_text(s,encoding='utf8')
            try:compare_report(f,sample)
            except ValueError:return False
            return True
        s=pack(sample)
        need(ok(s),'expected equality')
        for f0 in [s.replace('"allowance":1','"allowance":true'),s.replace('"allowance":1','"allowance":1.0'),
                s.replace('"digits":12','"digits":13'),'{"fault":"slot",'+s[1:],s.replace('source','slot'),s.replace('Y2','Y1'),
                s.replace('156037876581','156037876582'),s.replace('both fit','type forced')]:
            need(not ok(f0),'missed report change')
def check():
    need(shape(REF)=='hyperbola'and shape(LINE)=='line','shape')
    sizes=[7,9,13,15,17]
    count=Counter()
    for n in range(8,16):
        a,b=choose(n)
        for s in sizes:
            _,k=layout(s)
            for src in [False,True]:
                v=outcomes(('a'*k if src else'abc'[:k])*2)
                for chars in product('HL?',repeat=2*k):
                    i=sum('HL?'.index(t)*3**j for j,t in enumerate(chars))
                    r=report(s,n,src,''.join(chars))
                    need(len(r['rows'])==s,'print size')
                    need((None if r['changes']is None else tuple(map(len,r['changes'])))==v.get(i),i)
                    count[r['status']]+=1
    need(sum(count.values())==13392,'coverage')
    need(report(13,12,False,'LLHH')['status']=='neither example fits','two changes')
    need(report(13,12,False,'LHHH')['status']=='type forced','per-slot')
    need(report(13,11,False,'LHHH')['status']=='reference fits','precision')
    need(report(13,12,True,'LHHH')['status']=='inconsistent copies','pre-copy')
    need(report(13,12,True,'LLHH')['status']=='both fit','common source')
    need(report(9,12,False,'LH')['status']=='both fit','two alternatives')
    control(report(13,12,True,'LLHH'))
    print('PASS exact integer signs for 15 crossings on two paths at clocks 8 through 15')
    print('PASS',sum(count.values()),'records and eight altered reports',pack(count))
    print('Y1 and Y2 at twelve places',choose(12)[0][11:13],choose(12)[1][11:13])
if __name__=='__main__':check()
