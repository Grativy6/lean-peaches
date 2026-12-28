"""Read an observed 4-bit GG trace against the separately selected suite.
The generator below is a Rust demonstration. It does not inspect hardware."""
import argparse,json,sys
from pathlib import Path
from field import assess,load
TITLE='mark-trace/1'
def inspect(suite,trace):
    check=assess('GG',42,suite)
    if type(trace)!=dict or set(trace)!={'format','tests','marks','answers'} or trace['format']!=TITLE:
        raise ValueError('unknown trace format')
    assess('GG',42,dict(suite,tests=trace['tests']))
    if trace['tests']!=suite['tests']:raise ValueError('different inputs or order')
    m=trace['marks'];a=trace['answers'];rows=len(suite['tests'])
    for mat,maxval in ((m,15),(a,1)):
        if not(type(mat)==list and len(mat)==rows):raise ValueError('wrong height')
        for r in mat:
            if not(type(r)==list and len(r)==43 and all(type(x)==int and 0<=x<=maxval for x in r)):
                raise ValueError('invalid observations')
    fault=None;changed=None;errors=[]
    for r,w in enumerate(check['windows']):
        seen={}
        for k,x in enumerate(m[r]):
            answer=int(bool(w and w[0]<=k<=w[1]))
            if not changed and x!=m[0][k]:
                changed=dict(cut=k,first=m[0][k],row=r+1,observed=x)
            if not fault and x in seen and seen[x][1]!=answer:
                fault=dict(row=r+1,cuts=[seen[x][0],k],mark=x,truth=[seen[x][1],answer])
            seen[x]=(k,answer)
            if a[r][k]!=answer:errors.append(dict(row=r+1,cut=k,expected=answer,observed=a[r][k]))
    return dict(suite=check['status'],calls=rows*43,changedAtSameCut=changed,alias=fault,
                wrongAnswers=len(errors),firstWrong=errors[0]if errors else None)
def command(mode,cut,xs):return ' '.join(map(str,[mode,cut,*xs]))
def produce(exe,suite,mode,reverse=False):
    from transport import send
    assess('GG',42,suite)
    qs=[command(mode,k,xs) for xs in suite['tests'] for k in range(43)]
    got=send(exe,qs[::-1]if reverse else qs)
    if reverse:got.reverse()
    if any(len(s.split())!=2 for s in got):raise ValueError('a call has no answer')
    def channel(i):
        vals=[int(reply.split()[i])for reply in got]
        return [vals[p:p+43]for p in range(0,len(vals),43)]
    return dict(format=TITLE,tests=suite['tests'],marks=channel(0),answers=channel(1))
def input_bytes(p):
    with p.open('rb')as f:return f.read(65537)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('suite',type=Path,help='Independent GG 42 scope with ordered lists')
    opts=ap.add_mutually_exclusive_group(required=True)
    opts.add_argument('--read',type=Path)
    opts.add_argument('--simulate',choices=['base','alias','drift','decoder'])
    ap.add_argument('--save',type=Path,help='Optional new file for the simulated trace')
    args=ap.parse_args()
    try:
        case=load(input_bytes(args.suite))
        if args.read:
            if args.save:ap.error('--save requires --simulate')
            trace=load(input_bytes(args.read))
        else:
            from transport import build,here,TemporaryDirectory
            with TemporaryDirectory()as td:
                trace=produce(build(td,here/'port.rs',3),case,args.simulate)
        r=inspect(case,trace)
        if args.save:
            raw=json.dumps(trace,separators=(',',':')).encode()+b'\n'
            if len(raw)>65536:raise ValueError('trace too large')
            with args.save.open('xb')as f:f.write(raw)
        print(json.dumps(r,indent=2))
        return int(r['suite']!='complete' or any([r['changedAtSameCut'],r['alias'],r['wrongAnswers']]))
    except (OSError,ValueError,RecursionError)as e:
        print(json.dumps(dict(invalid=str(e))));return 2
if __name__=='__main__':sys.exit(main())
