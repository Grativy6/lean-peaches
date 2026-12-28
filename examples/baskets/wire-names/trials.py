"""Synthetic captures. The solver receives a plan and observed rows, never the planted permutation."""
from calibrate import *
from itertools import combinations
from tempfile import TemporaryDirectory
import hashlib,subprocess,re
specs=read(here/'plans.json')
cable=[7,4,11,2,5,9,3,10,8,6,1]
def observe(ask,plug,sequence):
    lines=[sum(1<<i for i,u in enumerate(plug)if m>>(u-1)&1)for m in ask['send']]
    vals=profile(lines,'totals')if ask['view']=='totals'else [lines[i]for i in sequence]
    return dict(format='wire-capture/1',measurements=vals)
def fixtures():
    for key,mode,n in [('four','named','named'),('four','shuffled','lost'),('five','shuffled','free'),('eleven','totals','counts'),('sample','shuffled','error')]:
        a=plan(key,mode);v=list(range(len(a['send'])))
        if mode=='shuffled'and key!='four':v.reverse()
        c=observe(a,cable,v)
        yield n,a,c,solve(a,c)
def exercise():
    # Connect the seven exhibits to the actual research roster and both source languages.
    winners=inventory()
    for j,(key,r)in enumerate(specs.items()):
        path=here/('challenge'if key=='sample'else'')
        mod='FindPins'if j<3 else'NoSilent'if j<6 else'FirstMiss'
        for lang,ext in [('lean','.lean'),('rocq','.v')]:
            s=(path/lang/(mod+ext)).read_text(encoding='utf8')
            expr=re.search(r'(?m)^(?:def|Definition) '+key+r'\s*:[^\n]*?\[([0-9,;]+)\]',s)
            need(expr and list(map(int,re.split('[,;]',expr[1])))==r,(key,lang))
        need(set(r)<=set(winners),'non-winner')
    expected=dict(four=[1,2,288],five=[1,1,96],eleven=[None,None,1],bright=[1,4,5760],
                  clearFive=[1,1,1152],fourteen=[None,None,1],sample=[1,2,72])
    seen=0;h=hashlib.sha256();bad=0;hidden=0
    for key,counts in expected.items():
        for mode,target in zip(MODES,counts,strict=True):
            if target is None:continue
            ask=plan(key,mode)
            for a,b in [(0,0),*combinations(range(11),2)]:
                plug=cable[:];plug[a],plug[b]=plug[b],plug[a]
                order=list(range(len(ask['send'])))
                if mode=='shuffled':
                    order=order[a%len(order):]+order[:a%len(order)]
                    if b%2:order.reverse()
                c=observe(ask,plug,order)
                got=solve(ask,c)
                need(got['solutions']==target and all(x in t for x,t in zip(plug,got['possible'],strict=True)),(key,a,b))
                h.update((pack(got)+'\n').encode());seen+=1
                if mode!='totals':
                    c['measurements'][0]^=1
                    need(solve(ask,c)['verdict']=='impossible','flipped bit')
                    bad+=1
            if mode=='shuffled':
                for perm in permutations(range(len(ask['send']))):
                    answer=solve(ask,observe(ask,cable,perm))
                    need(answer['solutions']==target and all(x in p for x,p in zip(cable,answer['possible'],strict=True)),key)
                    hidden+=1
    print('PASS',seen,'wire captures,',bad,'flipped bits,',hidden,'row orders',h.hexdigest())
    for key,a,c,r in fixtures():
        for part,t in zip(['plan','read','report'],[a,c,r],strict=True):
            p=here/'examples'/f'{key}-{part}.json'
            need(parse(p)==t and pack(parse(p))==pack(t),p)
        print(key,r['verdict'],r['solutions'])
    with TemporaryDirectory()as tmp:
        paths=[Path(tmp)/s for s in ('plan','read','answer')]
        _,a,c,t=next(fixtures())
        for p,data in zip(paths,[a,c,t],strict=True):p.write_text(pack(data))
        def check(code):
            x=subprocess.run([sys.executable,'-B',here/'calibrate.py',*paths[:2],'--compare',paths[2]],capture_output=True,timeout=10)
            need(not x.stderr and code==x.returncode,(x.stderr,x.stdout,code))
        check(0)
        for z in [pack(t).replace('"solutions":1','"solutions":true'),pack(t).replace('"named"','"shuffled"'),
                  '{"solutions":1,'+pack(t)[1:],pack(t).replace('"unique"','"open"'),pack(t).replace('1547','1548')]:
            paths[2].write_text(z);check(2)
        paths[2].write_text(pack(t))
        for z in [pack(c).replace('measurements','wrong'),pack(c).replace('[','[true,',1),'[]']:
            paths[1].write_text(z);check(2)
    print('PASS CLI agreement and eight negative controls')
if __name__=='__main__':exercise()
