"""Recompute every single-call failure. Verify the UI's public counterexample format."""
from reader import miss,inspect,load,HERE
from replay import check
import sys,json
def save(name,obj):
    p=HERE/'examples'/(name+'.json')
    if '--seed'in sys.argv and not p.exists():
        with p.open('xb')as f:f.write(json.dumps(obj,separators=(',',':')).encode()+b'\n')
    if load(p.read_bytes())!=obj:raise ValueError('saved case '+name)
def main():
    if not __debug__:raise SystemExit('Keep assertions enabled')
    for shape in ('seven','eight'):
        baseline=load((HERE/'examples'/(shape+'.json')).read_bytes())
        n=inspect(baseline)['calls']
        drops=[]
        for t,row in enumerate(baseline['tests']):
            for k in row['cuts']:
                less=miss(baseline,t,k)
                data=inspect(less);f=data['fault']
                device=dict(format='cut-reader/1',merge=f['merge'],marks=f['marks'],lookup=f['lookup'])
                one=check(less,device);full=check(baseline,device)
                assert one['wrongPaid']==0 and one['calls']==n-1 and one['missedPairs']>0
                assert full['wrongPaid']==1 and full['firstWrong']['list']==t+1 and full['firstWrong']['cut']==k
                drops.append(one['missedPairs'])
                if shape=='eight' and t==0 and k==16:
                    save('ninety-one',less);save('reader-16',device)
                    print('CONTROL',one,full)
        assert len(drops)==n
        print('PASS',shape,n,'omissions, unique witness counts from',min(drops),'to',max(drops))
    for key,value in [('format','bad'),('marks',[0]*41),('marks',[True]*43),('marks',[14]*43),
                      ('lookup',[]),('lookup',['0'*13]*8),('merge',[0,0]),('merge',[43,2])]:
        try:check(less,dict(device,**{key:value}))
        except ValueError:continue
        raise ValueError(key)
    print('PASS 8 bad reader records')
if __name__=='__main__':main()
