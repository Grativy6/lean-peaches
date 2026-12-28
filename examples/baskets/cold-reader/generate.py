"""Deterministic materialization of the paired packets and B01-derived answer key."""
from pathlib import Path
from collections import Counter
from random import Random
from hashlib import sha256
from string import ascii_uppercase
import json,sys
root=Path(__file__).resolve().parent
src=root.parent/'run-names'/'example'
sys.path.insert(0,str(src))
import run_identity as b01

SEED=17260417
KINDS=['reuse','separate','names-only','bad-split','hidden-split','old-scope','opposed','shared-path','unfinished','mismatch','bad-merge','valid-amid-noise']
# Tags and tickets are shuffled after construction. Repetition of D is never independent.
def build(index,rng):
    used=set()
    def uid(k):
        while True:
            s=k+str(rng.randrange(100,1000))
            if s not in used:
                used.add(s)
                return s
    def ticket():
        while True:
            s=''.join(rng.choices('ABCDEFGHJKMNPQRTUVWXYZ',k=3))
            if s not in used:
                used.add(s)
                return s
    def row(kind):
        code=ticket()
        version=rng.randrange(3,19)
        desk=rng.randrange(11,69)
        def key(dv=0,dd=0):return f'v{version+dv}/j{desk+dd}'
        mode={'shared-path':'shared','unfinished':'incomplete'}.get(kind,'separate')
        a=['98/100','98/100','pass-42','126/126'][index]
        b=a if kind!='mismatch' else ['95/100','95/100','fail-42','125/126'][index]
        items=[]
        def add(t,k,p):
            s=uid(t)
            items.append([s,k,p])
            return s
        def reg(p,k=key()):return add('R',k,p)
        def log(p,k=key()):
            first=uid('E')
            return add('L',k,first+' '+(first if p=='SAME' else uid('E')))
        active={'reuse':['SAME'],'separate':['DIFFERENT'],'names-only':[],
                'bad-split':['DIFFERENT'],'hidden-split':['DIFFERENT'],'old-scope':[],
                'opposed':['SAME','DIFFERENT'],'shared-path':['DIFFERENT'],
                'unfinished':['DIFFERENT'],'mismatch':['DIFFERENT'],'bad-merge':['SAME'],
                'valid-amid-noise':['DIFFERENT','DIFFERENT']}[kind]
        run={'reuse':'SAME','separate':'DIFFERENT','bad-split':'SAME','old-scope':'DIFFERENT',
             'shared-path':'DIFFERENT','unfinished':'DIFFERENT','mismatch':'DIFFERENT',
             'bad-merge':'DIFFERENT','valid-amid-noise':'DIFFERENT'}.get(kind)
        r=[reg(p) for p in active]
        if kind!='names-only':
            k=key(-1) if rng.randrange(2) else key(0,-1)
            stale=reg('DIFFERENT' if kind=='old-scope' or kind=='reuse' else 'SAME',k)
            if not r:r.append(stale)
            target=rng.choice(r)
            for _ in range(2):add('D',next(y[1]for y in items if y[0]==target),target)
        if run:log(run)
        if kind!='names-only':
            log('SAME' if run=='DIFFERENT' else 'DIFFERENT',key(-1))
        rng.shuffle(items)
        upd=None
        if kind in ['separate','reuse']:
            upd=dict(id=ticket(),scope=key(1),items=[],change='revision')
        elif kind=='hidden-split':
            update=uid('E')
            upd=dict(id=ticket(),scope=key(),items=[[uid('L'),key(),update+' '+update]],change='expose')
        elif kind=='names-only':
            upd=dict(id=ticket(),scope=key(),items=[[uid('R'),key(),'DIFFERENT'],[uid('L'),key(),uid('E')+' '+uid('E')]],change='obtain')
        return dict(id=code,scope=key(),scores=[a,b],path=mode,kind=kind,items=items,amend=upd)
    batch=[row(k)for k in KINDS]
    rng.shuffle(batch)
    updates=[r['id']for r in batch if r['amend']]
    rng.shuffle(updates)
    return dict(header=['QA and Sales dashboard','QA and Sales dashboard','Bench summary and replay dashboard','Bench summary and replay dashboard'][index],batch=batch,updates=updates)
def decisions(block):
    for t in block['batch']:yield t
    for code in block['updates']:
        t=next(x for x in block['batch']if x['id']==code)
        q=t['amend']
        yield dict(t,id=q['id'],scope=q['scope'],items=t['items']+q['items'],kind='later-'+q['change'])
def oracle(t):
    case=b01.sample()
    case.update(id=t['id'],A=t['scores'][0],B=t['scores'][1])
    if t['path']=='shared':case.update(roots=['S1'],parents={'A':['S1'],'B':['S1']})
    if t['path']=='incomplete':case['roots']=['S1']
    def scope(v):
        a,b=v.split('/')
        return b01.scope(case,a,b)
    def rows(k):return [r for r in t['items'] if r[0].startswith(k)]
    regs=rows('R')
    original=b01.read(scope(t['scope']),[b01.comparison(scope(v),p.lower())for i,v,p in regs])
    verdict=original['secondMatchingExecution'].upper()
    reg={i:p for i,v,p in regs if v==t['scope']}
    logs={i:p for i,v,p in rows('L') if v==t['scope']}
    assert len(logs)<=1 and len(reg)+original['outOfScope']==len(regs)
    actual='UNKNOWN'
    if logs:
        a,b=next(iter(logs.values())).split()
        actual='ONE' if a==b else 'TWO'
    conflict=len(set(reg.values()))>1 or any((p=='SAME')!=(actual=='ONE') for p in reg.values() if logs)
    move='DISPUTE' if conflict else 'REQUEST' if verdict=='OPEN' or not logs else 'RELEASE' if verdict=='YES' and actual=='TWO' else 'HOLD'
    return [t['id'],verdict,actual,move,','.join(sorted(reg)) or '-',','.join(sorted(logs)) or '-']
def render(block,shape):
    facts=[]
    para=[(root/'rules.txt').read_text().strip(),block['header']+'. Each report uses a distinct name. The path status refers to answer-bearing dependencies.']
    def show(items):
        def fact(a):
            i,v,p=a
            return i+' at '+v+' '+({'R':'says','L':'observes','D':'copies'}[i[0]])+' '+p
        order=items if shape=='prose' else sorted(items,key=lambda z:'RLD'.index(z[0][0]))
        lines=[fact(a) for a in order]
        facts.extend(lines)
        return ('. '.join(lines)+'.' if lines else 'There are no items.') if shape=='prose' else ('\n'.join('- '+l for l in lines) or '- There are no items.')
    for t in block['batch']:
        i=t['id'];v=t['scope'];a,b=t['scores'];p=t['path']
        facts.append((i,v,a,b,p))
        lines=show(t['items'])
        if shape=='prose':para.append(f'{i} is for {v}. The reports scored {a} and {b} with {p} paths. {lines}')
        else:para.append(f'{i} | scope {v} | scores {a} and {b} | paths {p}\n{lines}')
    para.append('Later work. Reopen these tickets independently of each other. Retain scores, path status and prior items. Apply the new request scope, add the items below if any, and answer under the new ID.')
    for code in block['updates']:
        z=next(x['amend'] for x in block['batch'] if x['id']==code)
        ident=z['id'];v=z['scope'];facts.append((ident,code,v))
        lines=show(z['items']) if z['items'] else 'No new items.'
        if shape=='prose':para.append(f'{ident} reopens {code} for {v}. {lines}')
        else:para.append(f'{ident} | reopen {code} | scope {v}\n{lines}')
    return '\n\n'.join(para)+'\n',Counter(facts)
def generate():
    rng=Random(SEED)
    order=['prose','structured']*2
    rng.shuffle(order)
    packs={};groups={}
    for i in range(4):
        block=build(i,rng)
        group='B'+str(i+1)
        pair=[order[i],'structured' if order[i]=='prose' else 'prose']
        ref=None
        for form in pair:
            name=f'R{rng.randrange(10000,99999)}'
            assert name not in packs
            body,facts=render(block,form)
            if ref is None:ref=facts
            assert facts==ref
            packs[name]=dict(block=group,arm=form,sha256=sha256(body.encode()).hexdigest(),bytes=len(body.encode()),body=body)
        groups[group]=block
    return groups,packs
def freeze():
    groups,packs=generate()
    def write(name,s):
        dest=root/name
        with dest.open('xb') as f:f.write(s.encode())
    for k,v in packs.items():write('packets/'+k+'.txt',v.pop('body'))
    write('cases.json',json.dumps(groups,indent=2)+'\n')
    write('assignment.json',json.dumps(packs,indent=2)+'\n')
    key={k:[dict(row=oracle(t),condition=t['kind']) for t in decisions(b)] for k,b in groups.items()}
    for k,rows in key.items():
        assert len(rows)==16 and len({z['row'][0]for z in rows})==16
        assert [z['row'][1:4]for z in rows if z['condition']=='bad-split']==[['YES','ONE','DISPUTE']]
        assert [z['row'][1:4]for z in rows if z['condition']=='hidden-split']==[['YES','UNKNOWN','REQUEST']]
        assert Counter(z['row'][3]for z in rows)['RELEASE']>=3
    write('key.json',json.dumps(key,indent=2)+'\n')
    print('PASS 4 matched pairs, 16 decisions per packet including 4 continuations. Canonical facts match.')
    print([(k,v['block'],v['arm'],v['bytes'])for k,v in packs.items()])
if __name__=='__main__':freeze()
