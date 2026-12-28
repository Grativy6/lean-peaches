"""Compare explicit reference probes, position masks and measured program replies.
Positive and negative refer to decisions.
"""
from transport import here,desk,build,send,sha,need,emit,check,visit,hashlib,TemporaryDirectory,sys
from reader import inspect,plan,miss,unpack,span,valid,PAIRS,group,ACTIVE,CUTS,load
import re,copy,json
bench=desk/'where-to-cut'
def specs():
    statements=(here/'Frontier.terms').read_text()
    for ext in ('lean','v'):
        code=(here/('Frontier.'+ext)).read_text()
        for body in statements.split('@@ ')[1:]:
            need(body.split('\n',1)[1].strip() in code,'unmatched proof table')
    raw=[list(map(int,r.split()))for r in re.findall(r'\(mk ([0-9 ]+)\)',statements)]
    need(len(raw)==15,'two schedules')
    return {'seven':raw[:7],'eight':raw[7:]}
def wire(obj):
    bits=['GG42']
    for rec in obj['tests']:
        bits.append(','.join(map(str,rec['rows']))+'/'+''.join('*'if i in rec['cuts']else'.'for i in CUTS))
    return ' '.join(bits)
def show(report):
    hist=','.join(k+':'+str(n)for k,n in report['multiplicity'].items())
    bad=report['fault']
    return f"{report['live']} {report['outside']} {hist} "+(','.join(map(str,bad['merge']))if bad else'-')
def make(name,entries):
    data=plan(entries)
    file=here/'examples'/(name+'.json')
    if '--seed'in sys.argv and not file.exists():
        file.parent.mkdir(exist_ok=True)
        with file.open('xb')as f:f.write(json.dumps(data,separators=(',',':')).encode()+b'\n')
    need(load(file.read_bytes())==data,name)
    asks,ranges=unpack(data)
    need(ranges==[tuple(e[:2])for e in entries],name+' realizes intended cuts')
    report=inspect(data)
    need(not report['missed'] and report['calls']=={'seven':114,'eight':92}[name],report)
    holes=[];cases=[(wire(data),show(report))]
    for t,u in enumerate(asks):
        for k in sorted(u):
            bad=miss(data,t,k)
            r=inspect(bad)
            need(r['missed']>0,'wasted call')
            cases.append((wire(bad),show(r)))
            fault=r['fault']
            # This is an executable adversary: one fixed mark table and one lookup
            # row per distinct payload. It sees the symbol, never the cut itself.
            i,j=fault['merge']
            need(k in (i,j) and i in ACTIVE and fault['marks'][i]==fault['marks'][j],'pair')
            need(len(set(fault['marks']))<=14,'room')
            need(span(tuple(fault['challenge']))==(i,i),'falsifier')
            for p,a in enumerate(asks):
                for cut in a:
                    value=int(fault['lookup'][p][fault['marks'][cut]])
                    need((value!=valid(ranges[p],cut))==(t==p and k==cut),'hidden fault')
            holes.append([t,k,r['missed'],i,j])
    # All subsets of whole test lists, including the empty list.
    for mask in range(1<<len(asks)):
        sub=dict(data,tests=[x for j,x in enumerate(data['tests'])if mask>>j&1])
        cases.append((wire(sub),show(inspect(sub))))
    return data,dict(**report,holes=holes,plan=entries),cases
def direct(table):
    return all(table[i]!=table[j] for i,j in PAIRS)
def program(exe,data,mode):
    req=[];patterns=[];correct=[]
    for t,r in enumerate(data['tests']):
        xs=r['rows']
        for k in r['cuts']:
            req.append(' '.join(map(str,[mode,k,*xs])))
            bit=group(k)
            passed=valid(span(tuple(xs)),k)
            correct.append(passed)
            if mode=='alias'and k==16:bit=passed=0
            if mode=='drift'and xs[0]==0:bit=bit+1 if bit%2==0 else bit-1
            if mode=='decoder'and k==21:passed=1-passed
            patterns.append(f'{bit} {passed}')
    check(exe,req,patterns,0)
    observed=send(exe,req)
    marks={};drift=[];errors=[]
    for t,(q,response,v)in enumerate(zip(req,observed,correct,strict=True)):
        mark,out=map(int,response.split());k=int(q.split()[1])
        if marks.setdefault(k,mark)!=mark:drift.append(k)
        if out!=v:errors.append(t+1)
    need(len(marks)==43,'unsampled position')
    return req,observed,dict(calls=len(req),mistakes=errors,changedAtCut=sorted(set(drift)),
                             firstMarkPerCutAdequate=direct(marks))
def main():
    signals={};rows=[];inputs={}
    for name,entries in specs().items():
        obj,r,cases=make(name,entries)
        rows.extend(cases);inputs[name]=obj;signals[name]=r
    invalid=['','GG41','GG42 1/*','GG42 '+'0,'*41+'128/'+'*'*43,'GG42 '+'0,'*41+'0/'+'1'*43,
             'GG42 '+'0,'*41+'0/'+'*'*42,'GG42'+(' '+'0,'*41+'0/'+'*'*43)*2]
    rows.extend((req,'invalid')for req in invalid)
    queries,answers=map(list,zip(*rows,strict=True))
    # A mark circuit may differ at the one position we omitted.
    table=[group(i)for i in CUTS]
    need(direct(table),'direct base')
    for i in CUTS:
        bad=table[:];bad[i]=table[15 if i!=15 else 0]
        need(not direct(bad) and all(bad[j]==table[j]for j in CUTS if j!=i),'mark mutation')
    runs={}
    with TemporaryDirectory()as d:
        for level in (0,3):
            digest=hashlib.sha256()
            check(build(d,here/'columns.rs',level),queries,answers,1)
            visit(digest,queries,answers)
            exe=build(d,bench/'port.rs',level)
            for name,obj in inputs.items():
                for mode in ('base','alias','decoder','drift'):
                    req,reply,report=program(exe,obj,mode);visit(digest,req,reply)
                    need((mode in ('alias','decoder'))==bool(report['mistakes']),'wrong control')
                    need((mode=='drift')==bool(report['changedAtCut']),'drift control')
                    need(runs.setdefault(name+'-'+mode,report)==report,'build mismatch')
            calls=sum(r['calls']for r in runs.values())
            need(calls==824,'port coverage')
            if level==0:h=digest.hexdigest()
            else:need(h==digest.hexdigest(),'hash mismatch')
    rec=dict(b=22,folder='below-the-roof',digest=h,levels=[0,3],orders=['forward','reverse'],
        requests=len(queries)+calls,programCalls=calls,schedules=len(queries),invalid=len(invalid),
        source={p.name:sha(p)for p in [here/'measure.py',here/'columns.rs',here/'reader.py',here/'transport.py',
            bench/'field.py',bench/'port.rs',desk/'one-step-away/readers.py',desk/'quiet-line/compare.py',
            here/'Frontier.lean',here/'Frontier.v',here/'Frontier.terms']},
        directChanges=43,control=dict(index=2,answer=answers[1]),programs=runs,signals=signals)
    emit(rec,'rows22.json')
if __name__=='__main__':main()
