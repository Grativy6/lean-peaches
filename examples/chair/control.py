"""Independent finite checks of the public data, using only the standard library."""
from itertools import product
from pathlib import Path
import json

here=Path(__file__).resolve().parent
rows=json.loads((here/"cases.json").read_bytes())
assert __debug__ and len(rows)==17

def receipt(status,rev,lost=False):
    return dict(scope=17,revision=rev,status=status,lost=lost)

def read(votes,rev):
    loss=None in votes
    return receipt("hold" if False in votes else ("unknown" if loss else "ready"),rev,loss)

def wire(item):
    return json.dumps(item,sort_keys=True,separators=(",",":"))

def change(votes,origin,target,value,scope=17,rev=0,base=0):
    out=votes.copy()
    if origin==target and scope==17 and rev==base:
        out[target]=value
        rev+=1
    return out,rev

def check_lean():
    profiles=set()
    for i,row in enumerate(rows):
        start=[j!=i for j in range(17)]
        after,rev=change(start,i,i,True)
        restored,r2=change(after,i,i,False,rev=rev,base=rev)
        missing=[None if j==i else v for j,v in enumerate(start)]
        assert rev==1 and r2==2
        expected=dict(
            initial=read(start,0),afterRelays=read(start,0),reaffirmed=read(start,1),
            lifted=read(after,rev),withdrawn=read(restored,r2),
            replay=read(*change(restored,i,i,True,rev=r2,base=0)),
            otherScope=read(*change(start,i,i,True,scope=18)),
            unauthenticated=read(*change(start,None,i,True)),
            oldReceipt=receipt("unknown",r2,True),lostPacket=receipt("unknown",1,True),
            missingNo=read(missing,1),missingYes=read([None if j==i else v for j,v in enumerate(after)],1),
            silentYes=read([True if x is None else x for x in missing],1),
            silentNo=read([False if x is None else x for x in missing],1),
            renewed=read(*change(start,i,i,True,rev=1,base=1)),byActor=[])
        for j in range(17):
            expected["byActor"].append(dict(
                selfYes=read(*change(start,j,j,True)),
                claimsOther=read(*change(start,j,i,True)),
                fromReadyToNo=read(*change(after,j,j,False,rev=1,base=1)),
                dropAnotherRow=read([None if k==j else v for k,v in enumerate(start)],0)))
        assert row==expected
        profile=tuple(x['selfYes']['status'] for x in row['byActor'])
        assert profile.count('ready')==1 and profile[i]=='ready'
        profiles.add(profile)
    assert len({wire(r['initial']) for r in rows})==1
    assert len(profiles)==17
    assert len({wire(r['lifted']) for r in rows})==1
    print("17 owners x 17 actors. All emitted records agree. One initial public view, 17 update profiles.")
    print("Other actors cannot clear a sole refusal:",17*16,"outsider pairs tested both as themselves and claiming the owner's seat.")

def partial():
    total=0
    for n in range(1,8):
        for partial in product([True,False,None],repeat=n):
            total+=1
            possible=set()
            for lost in product([True,False],repeat=partial.count(None)):
                fill=iter(lost)
                possible.add(all([next(fill) if i is None else i for i in partial]))
            label={frozenset({True}):"ready",frozenset({False}):"hold",
                   frozenset({True,False}):"unknown"}[frozenset(possible)]
            assert read(partial,0)==receipt(label,0,None in partial)
    print(total,"partial rosters through seven chairs matched all compatible completions.")

def full():
    silent=0
    total=0
    for vote in range(1<<17):
        no=((1<<17)-1)^vote
        for i in range(17):
            keep=((1<<17)-1)^(1<<i)
            other_no=no&keep
            clear_after_self_yes=(vote|(1<<i))==(1<<17)-1
            assert clear_after_self_yes==(other_no==0)
            false_authorization=(other_no==0 and no!=0)
            assert false_authorization==(no==1<<i)
            silent+=false_authorization
            total+=1
    print(total,"complete roster / one erased seat pairs.",silent,"false clearances under 'no visible objection'.")
    assert silent==17

if __name__=="__main__":
    check_lean()
    partial()
    full()
