"""Finite measurements of a software test port. Capture marks and decisions separately."""
from transport import here,desk,build,send,sha,need,visit,emit,hashlib,sys,TemporaryDirectory
from field import load,numbers
from capture import inspect,produce,command
import json,copy
def oracle(rows,mode):
    # Work directly with the obligations of all 120 targets and exact row labels.
    # Every viable interval endpoints pair is obtained without decoding the symbol.
    hits=[[i for i,x in enumerate(rows) if (x^s).bit_count()<=1] for s in range(128) if s.bit_count()>1]
    values=[];marks=[]
    for k,correct in enumerate(numbers(42,'GG')):
        mark=correct
        answer=int(all(g and g[0]<k<=g[-1] for g in hits))
        if mode=='alias' and k==16:mark=answer=0
        if mode=='drift' and rows[0]==0:mark=correct+1 if correct%2==0 else correct-1
        if mode=='decoder' and k==21:answer=1-answer
        values.append(answer);marks.append(mark)
    return marks,values

def main():
    inputs=[here/'examples'/(s+'.json')for s in ('seven','every-boundary','duplicate')]
    suites={p.stem:load(p.read_bytes())for p in inputs}
    levels=[0,3];modes=['base','alias','drift','decoder']
    observations={}; reports={};digest=hashlib.sha256()
    with TemporaryDirectory()as tmp:
        for level in levels:
            exe=build(tmp,here/'port.rs',level)
            for name,obj in suites.items():
                for mode in modes:
                    key=name+'-'+mode
                    for rev in (False,True):
                        trace=produce(exe,obj,mode,rev)
                        if key in observations:need(trace==observations[key],'repetition or order drift')
                        else:
                            observations[key]=trace
                            reports[key]=inspect(obj,trace)
                            for i,xs in enumerate(obj['tests']):
                                marks,ans=oracle(xs,mode)
                                need(marks==trace['marks'][i] and ans==trace['answers'][i],key)
                                visit(digest,[command(mode,k,xs)for k in range(43)],
                                  [f'{x} {y}'for x,y in zip(marks,ans,strict=True)])
            invalid=['','base 1 0','test 42 '+'0 '*42,'base 43 '+'0 '*42,'alias 16 128 '+'0 '*41,'base 00 '+'0 '*42]
            need(send(exe,invalid)==['invalid']*len(invalid),'bad request accepted')
    for key,r in reports.items():
        name,mode=key.rsplit('-',1)
        need((r['suite']=='complete')==(name=='seven'),key)
        need(bool(r['alias'])==(mode=='alias'and name!='every-boundary'),key)
        need(bool(r['changedAtSameCut'])==(mode=='drift'),key)
        expect={'seven':2,'every-boundary':0,'duplicate':3}[name]if mode=='alias'else 7 if mode=='decoder'else 0
        need(r['wrongAnswers']==expect,key)
        file=here/'traces'/(key+'.json')
        if '--seed'in sys.argv and not file.exists():
            file.parent.mkdir(exist_ok=True)
            with file.open('xb')as f:f.write(json.dumps(observations[key],separators=(',',':')).encode()+b'\n')
        need(load(file.read_bytes())==observations[key],'saved trace drift')
    clean=observations['seven-base']
    for field,val in [('marks',16),('answers',True),('tests',-1)]:
        bad=copy.deepcopy(clean);bad[field][0][0]=val
        try:inspect(suites['seven'],bad)
        except ValueError:continue
        raise ValueError('accepted invalid '+field)
    bad=copy.deepcopy(clean);bad['tests'].reverse()
    try:inspect(suites['seven'],bad)
    except ValueError:pass
    else:raise ValueError('different rows accepted')
    edit=copy.deepcopy(clean);edit['answers'][2][19]^=1
    r=inspect(suites['seven'],edit)
    need(r['firstWrong']==dict(row=3,cut=19,expected=1,observed=0)and r['wrongAnswers']==1,r)
    payload=dict(b=22,requests=sum(r['calls']for r in reports.values()),digest=digest.hexdigest(),
        levels=levels,orders=['forward','reverse'],invalid=6,invalidTraces=4,control=r['firstWrong'],reports=reports,
        source={p.name:sha(p)for p in [*inputs,here/'port.rs',here/'capture.py',here/'port_check.py',here/'field.py',here/'transport.py',desk/'quiet-line/compare.py',desk/'one-step-away/readers.py']})
    emit(payload,'port.json')
if __name__=='__main__':main()
