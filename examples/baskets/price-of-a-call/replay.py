"""Run a candidate symbol table and a decoder on a supplied call sheet.
Tables are data. No program is read from either input.
"""
from reader import inspect,unpack,valid,load,CUTS,verify
from pathlib import Path
import argparse,json
def check(data,device):
    masks,win=unpack(data)
    verify(type(device)==dict and set(device)=={'format','merge','marks','lookup'} and
           device['format']=='cut-reader/1','expected cut-reader/1')
    m=device['marks'];look=device['lookup'];pair=device['merge']
    verify(type(m)==list and len(m)==43 and all(type(x)==int and 0<=x<14 for x in m),'expected 43 marks in 0..13')
    verify(type(look)==list and len(look)==len(win) and all(type(x)==str and len(x)==14 and not set(x)-set('01')for x in look),'expected 14 answers per list')
    verify(type(pair)==list and len(pair)==2 and all(type(x)==int and x in CUTS for x in pair) and
           pair[0]!=pair[1] and m[pair[0]]==m[pair[1]],'incorrect collision report')
    def answer(t,mark):return int(look[t][mark])
    bad=[];unpaid=[];total=0
    for t,(called,w)in enumerate(zip(masks,win,strict=True)):
        for k in CUTS:
            reply=answer(t,m[k]);expected=valid(w,k)
            if k in called:total+=1
            if reply!=expected:
                (bad if k in called else unpaid).append(dict(list=t+1,cut=k,expected=expected,actual=reply))
    return dict(calls=total,missedPairs=inspect(data)['missed'],wrongPaid=len(bad),
                firstWrong=next(iter(bad),None),wrongUnasked=len(unpaid),firstUnasked=next(iter(unpaid),None))
def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sheet',type=Path);ap.add_argument('reader',type=Path)
    a=ap.parse_args()
    def read(p):
        with p.open('rb')as f:return load(f.read(65537))
    try:
        r=check(read(a.sheet),read(a.reader))
        print(json.dumps(r,indent=2))
        return int(bool(r['wrongPaid']))
    except (OSError,ValueError,RecursionError)as e:
        print(json.dumps(dict(status='invalid',reason=str(e))));return 2
if __name__=='__main__':raise SystemExit(run())
