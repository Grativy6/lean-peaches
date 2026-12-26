"""Compare supplied policy pairs. Regenerate both directions and each cell of the decision table."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil,re
from check import build,call,scope,compare,group_list,bits,headings,probe,line
from verify import common,ROOT,run,require,digest,PINS,OLD,EXTRA,LEAN,ROCQ

def number(s):
    require(type(s) is str and re.fullmatch('0|[1-9][0-9]?',s),'Expected a short unsigned decimal')
    return int(s)

def parse(req):
    require(req.isascii() and len(req)<=256,'Short ASCII requests only')
    z=req.split()
    require(len(z)>=6 and z[0]=='compare','Expected compare t k h l m and two sheets of rival words')
    t,k,h,l,m=map(number,z[1:6])
    require(m<=5 and t<=5 and h<=5 and k<=17 and l<=17,'Use at most five rivals and five items per sheet. Caps are 0 to 17.')
    require(len(z)==6+2*m,'Wrong number of comparison words')
    def side(s,n,y):
        require(all((w=='-' if s==0 else len(w)==s and set(w)<=set('01')) for w in y),'Malformed word')
        return s,n,y
    return side(t,k,z[6:6+m]),side(h,l,z[6+m:])

def programs(d):
    return [build(d,i) for i in (0,3)],build(d,3,'groups')

def direction(text):
    tokens=text.split()
    ints=lambda s:[int(x) for x in s.split(',')]
    if tokens[0]=='keeps':return dict(keeps=True,mapping=ints(tokens[1]))
    require(tokens[0]=='switch','comparison mode')
    return dict(keeps=False,selection=int(tokens[1]),prior_mask=int(tokens[2]),order=ints(tokens[3]))

def trial(progs,req):
    tools,prev=progs
    a,b=[scope(t,k,x) for t,k,x in parse(req)]
    reply=compare(a,b)
    for tool in tools:require(call(tool,[req])==[reply],'Rust compare')
    counts,slots,forward,backward=reply.split(' | ')
    def totals(s):return [int(x) for x in s.split(',')]
    return dict(request=' '.join(req.split()),response=reply,totals=totals(counts),
        positions=[totals(z) for z in slots.split()],blue_to_gold=direction(forward),
        gold_to_blue=direction(backward),blue_rules=sorted(group_list(prev,a)),gold_rules=sorted(group_list(prev,b)))

def samples():
    return [
      'compare 4 1 4 1 5 0111 0101 1001 1010 0100 1011 0101 0101 0110 1000',
      'compare 2 1 2 2 2 01 10 01 10',
      'compare 2 1 3 1 2 01 10 011 101',
      'compare 2 1 2 1 2 01 10 10 01',
      'compare 0 0 0 1 0',
      'compare 1 0 1 1 2 1 0 1 0',
      'compare 3 2 3 1 3 001 010 100 001 010 100',
      'compare 3 1 3 2 3 011 101 110 011 101 110',
      'compare 2 2 0 0 2 00 01 - -',
      'compare 4 2 4 2 3 0111 1110 0000 0011 1100 0000']

def render(rows,lean):
    out=[(ROOT/'proof'/('Reader.lean' if lean else 'Reader.v')).read_text().rstrip()]
    def array(xs):return '['+(', ' if lean else ';').join(map(str,xs))+']'
    def flags(xs):return array('true' if x else 'false' for x in xs)
    def table(n,values,mask=False):
        data=flags(values) if mask else array(values)
        lo='false' if mask else '0'
        typ='Bool' if mask else 'Nat'
        out.append(f'def {n} (i : Nat) : {typ} := {data}[i]?.getD {lo}' if lean else
                   f'Definition {n} (i : nat) : {typ.lower()} := nth i {data} {lo}.')
    def proof(name,stmt,command):
        if lean:out.append(f'theorem {name} : {stmt} := by\n  exact {command}')
        else:out.append(f'Theorem {name} : {stmt}.\nProof. exact ({command}). Qed.')
    def grid(name,matrix):
        cells=array(flags(row) for row in matrix)
        out.append(f'def {name} (i x : Nat) : Bool := ({cells}[i]?.getD [])[x]?.getD false' if lean else
                   f'Definition {name} (i x : nat) : bool := nth x (nth i {cells} []) false.')
    def mask(q,n):return [q>>i&1 for i in range(n)]
    refl=' rfl' if lean else ' eq_refl'
    for j,item in enumerate(rows):
        sides=parse(item['request'])
        m=len(sides[0][2])
        out.append('')
        for key,(t,k,words) in zip(['blue','gold'],sides,strict=True):
            flag=f'{key}{j}'
            grid(flag,[[w[i]=='0' for w in words] for i in range(t)])
            raw=f'{t} {k} {m+1} (Bill {flag}) FirstOnly'
            proof('target_'+flag,'FinalOnly '+raw,'reachable '+raw+refl)
            book=item[key+'_rules']
            grid('rules_'+flag,[[False]+mask(z,m) for z in book])
            section=f'{m} 0 {len(book)} rules_{flag}'
            term=(f'check_row target_{flag} {section} (by decide) rfl (by decide +kernel)' if lean else
                  f'check_row {raw} target_{flag} {section} ltac:(lia) eq_refl ltac:(vm_compute;reflexivity)')
            proof('book_'+flag,'Row '+raw+' '+section,term)
        t,k,_=sides[0];h,l,_=sides[1]
        left=f'{t} {k} blue{j}'
        right=f'{h} {l} gold{j}'
        for key,first,last in [('blue_to_gold',left,right),('gold_to_blue',right,left)]:
            move=item[key];name=f'{key}_{j}'
            base=f'{m} {first} {last}'
            if move['keeps']:
                table('map_'+name,[x-1 for x in move['mapping']])
                body=base+' map_'+name
                proof('move_'+name,'NoLoss '+body,'transfer '+body+refl)
            else:
                table('trail_'+name,[x-1 for x in move['order']])
                body=base+' '+str(move['selection']-1)+' trail_'+name
                proof('move_'+name,'Lost '+body,'counter '+body+(' (by decide +kernel)' if lean else ' ltac:(vm_compute;lia)')+refl*2)
        for i,value in enumerate(item['totals']):
            bits2=f'{str(bool(i&1)).lower()} {str(bool(i&2)).lower()}'
            body=f'{m} {left} {right} {bits2}'
            proof(f'cell_{j}_{i}',f'Tally {m} (cell {body})={value}',
                f'counted {body} {value}'+(' (by decide +kernel)' if lean else ' ltac:(vm_compute;reflexivity)'))
    return '\n'.join(out)+'\n'

def all_names(rows):
    ans=['reachable','check_row','counter','transfer','counted']
    for j in range(len(rows)):
        ans+=['target_blue'+str(j),'book_blue'+str(j),'target_gold'+str(j),'book_gold'+str(j)]
        ans+=[f'move_blue_to_gold_{j}',f'move_gold_to_blue_{j}']
        ans.extend(f'cell_{j}_{i}' for i in range(4))
    return ans

def sources(rows):
    return {'Invoice.lean':render(rows,True).encode(),'Invoice.v':render(rows,False).encode()}

def prepare(d):
    shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
    require('4.37.0-rc1' in run(d,'lean','--version'),'Lean version')
    for name in [*PINS,LEAN.stem]:
        p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
        if name in PINS:require(digest(p)==PINS[name],name)
        shutil.copyfile(p,d/p.name)
        run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
    for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
        shutil.copyfile(p,d/p.name)
        run(d,'rocq','c','-q',p.name)

def replay(d,files,rows,extras=()):
    # Always compile freshly constructed proof terms, even during a comparison.
    for name in ('Invoice.lean','Invoice.v'):(d/name).write_bytes(files[name])
    run(d,'lean','-j2','-DwarningAsError=true','-o','Invoice.olean','Invoice.lean')
    names=all_names(rows)+list(extras)
    (d/'Detail.lean').write_text('import Invoice\n'+''.join('#print axioms '+k+'\n' for k in names))
    report=run(d,'lean','-j2','-DwarningAsError=true','Detail.lean').strip()
    lines=report.splitlines()
    require(len(lines)==len(names),'Lean claim count')
    for name,v in zip(names,lines):
        a=re.fullmatch("'"+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])",v)
        require(a and (not a[1] or set(a[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),v)
    print(report)
    nd=d/'Receipt.ndjson'
    with nd.open('wb') as f:run(d,'leanexport','Invoice','--',*names,stream=f)
    h=digest(nd)
    require('Lean default kernel accepts' in run(d,'leanchecker','--from-export',str(nd)),'Lean replay')
    out=run(d,'lean4lean','-v','--import',str(nd))
    added={l.split('adding thmDecl ',1)[1].split()[0] for l in out.splitlines() if 'adding thmDecl ' in l}
    require(set(names)<=added and h==digest(nd),'lean4lean receipt')
    print('PASS Lean receipt in both readers',h,flush=True)
    run(d,'rocq','c','-q','Invoice.v')
    (d/'Detail.v').write_text('Require Invoice.\n'+''.join('Print Assumptions Invoice.'+k+'.\n' for k in names))
    proof=run(d,'rocq','c','-q','Detail.v')
    require(proof.count('Closed under the global context')==len(names) and 'Axioms:' not in proof,proof)
    run(d,'rocqchk','-silent','Invoice')
    print('PASS Rocq receipt and dependency check',digest(d/'Invoice.v'),flush=True)

if __name__=='__main__':
    import copy
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        rows=[trial(progs,s) for s in samples()]
        for item in rows:print(item['request'],'=>',item['response'])
        files=sources(rows)
        for name,b in files.items():require(b==(ROOT/'examples'/name).read_bytes(),'example drift')
        prepare(d)
        replay(d,files,rows)
        a=rows[0]
        fake=copy.deepcopy(a);fake['totals']=[372,0,0,348]
        move=copy.deepcopy(a);move['blue_to_gold']['order']=[2,6,1,3,4,5]
        swap=copy.deepcopy(a);swap['gold_to_blue']['selection']=1
        no=copy.deepcopy(a);no['gold_rules'].pop(0)
        extra=copy.deepcopy(a);extra['blue_rules'].append(31)
        path=copy.deepcopy(rows[3]);path['blue_to_gold']['mapping']=[1,2]
        logo=copy.deepcopy(a);logo['blue_to_gold']=dict(keeps=True,mapping=[1,2,3,4])
        controls=[('all decisions agree, both scores stay 348',fake,'counted'),
                  ('substitute the reverse witness',move,'counter'),
                  ('substitute the source selection',swap,'counter'),
                  ('missing rule',no,'check_row'),
                  ('redundant rule',extra,'check_row'),
                  ('assume identity instead of a valid renaming',path,'transfer'),
                  ('replace the lost order with a map',logo,'transfer')]
        for reason,entry,step in controls:
            for lean,cmd in [(True,['lean','-j2','-DwarningAsError=true','Wrong.lean']),
                             (False,['rocq','c','-q','Wrong.v'])]:
                p=d/cmd[-1]
                body=render([entry],lean)
                p.write_text(body,encoding='utf8',newline='\n')
                msg=run(d,*cmd,error=True)
                loc=re.search(r'Wrong\.lean:(\d+):' if lean else r'Wrong\.v", line (\d+),',msg)
                lines=[i for i,s in enumerate(body.splitlines(),1) if
                       ('exact '+step+' ' if lean else 'exact ('+step+' ') in s]
                expected=(('mismatch','evaluates to','false','tactic `decide` failed') if lean else
                          ('expected to have type','unable to unify','not a reflexive relation'))
                require(loc and int(loc[1]) in lines and any(x in msg.lower() for x in expected)
                    and not re.search('timeout|heartbeats|unknown identifier|not found|syntax error',msg,re.I),msg[:850])
                print('REJECT',reason,p.name,digest(p))
        print('PASS',len(rows),'targets,',len(all_names(rows)),'audited declarations and',len(controls),'rejections per prover.')
