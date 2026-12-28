"""What is the old YES about? Check B01's handoff reader against B02's original Rust API."""
from itertools import product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json,subprocess,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'cold-reader'))
from handoff_check import compare
def need(ok,x):
    if not ok:raise ValueError(x)
def control():
    contract={'case':'quote A','scope':'Desk 1 / occurrence mark / age 2','evidence':{
              'terms':'2400','slot':'1','party':'buyer','issue':'Wednesday'}}
    monday={**contract,'evidence':{**contract['evidence'],'slot':'0','issue':'Monday'}}
    def projected(row,keep):
        return {**row,'evidence':{k:row['evidence'][k]for k in keep}}
    for label,fields,changed in [('price alone',['terms'],[]),('with mark',['terms','slot'],['slot']),
                                ('with ordinal',['terms','issue'],['issue'])]:
        a,b=projected(contract,fields),projected(monday,fields)
        need(compare(a,b)['changed']==changed,label)
        print('ABA',label,compare(a,b))
    # Compare one identical issuance against itself under different demands.
    a=projected(contract,['terms','slot'])
    need(compare(a,a)['status']=='equal','shared source')
    closed={**contract,'evidence':{**contract['evidence'],'party':'buyer and seller'}}
    need(compare(contract,closed)['changed']==['party'],'roles')
    need(compare(projected(closed,['terms','slot']),a)['status']=='equal','projection')
    reset={**a,'scope':'Desk 2 / occurrence mark / age 2'}
    need(compare(a,reset)['boundary']==['scope'],'reissue')
    print('PASS restart and same-mark/different-role controls. With missing role both images are equal.')

def suite():
    requests=[];results=[];tally=Counter()
    for n in range(1,7):
        for xs in product((2400,2550),repeat=n):
            for d,k in product(range(7),range(1,4)):
                requests.append(' '.join(map(str,(d,k,*xs))))
                accepted=[]
                for term in xs:
                    if accepted[max(0,len(accepted)-d):].count(term)<k:accepted.append(term)
                    else:tally['refused']+=1
                j=len(accepted)-1
                entries=[]
                for i,term in enumerate(accepted):
                    slot=accepted[:i].count(term)%k
                    # Use equality of actual issue indices for in-range observations.
                    if j-i<=d:
                        match=i==j
                        tally['in scope' if i==j else 'old in scope']+=1
                    else:
                        match=(term==accepted[j] and accepted[:j].count(term)%k==slot)
                        tally['too old']+=1
                        if match:tally['false same if age asserted']+=1
                    if term==accepted[j] and j-i<=d and i!=j:tally['price would collide']+=1
                    entries.append(f'{i}/{term}-{slot}/???????'+('S' if match else 'D'))
                results.append(' '.join(entries))
    need(len(requests)==len(set(requests))==2646,'population')
    need(tally['false same if age asserted']>0,'no too-old control')
    for ex,s in [('2 2 2400 2550 2400','0/2400-0/???????D'),('1 2 2400 2400 2400','0/2400-0/???????S')]:
        need(results[requests.index(ex)].split()[0]==s,ex)
    print('Quoted histories',len(requests),dict(tally))
    print('Checked issue comparisons',sum(len(s.split())for s in results),'times eight host contexts')
    return requests,results

def execute():
    control()
    req,expected=suite()
    with TemporaryDirectory() as dest:
        lib=Path(dest)/'liboffer.rlib'
        exe=Path(dest)/'carry'
        for level in ['0','3']:
            args=['rustc','-Dwarnings','--edition=2021','-C','opt-level='+level]
            subprocess.run([*args,'--crate-type=lib','--crate-name=offer',here.parent/'revisions/rust/offer.rs','-o',lib],check=True,timeout=45)
            subprocess.run([*args,'--extern','offer='+str(lib),here/'carry.rs','-o',exe],check=True,timeout=45)
            got=subprocess.run([exe],input=('\n'.join(req)+'\n').encode(),capture_output=True,check=True,timeout=40)
            need(not got.stderr and got.stdout==('\n'.join(expected)+'\n').encode(),'issue identity')
            print('MATCH',level,sha256(got.stdout).hexdigest())
if __name__=='__main__':execute()
