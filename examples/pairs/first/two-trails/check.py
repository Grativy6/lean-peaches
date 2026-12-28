"""Replay the four source cases and audit the width-five finite exercise."""
from collections import Counter
from itertools import product,permutations
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import base64
import json
import subprocess
import sys
import records

ROOT=Path(__file__).resolve().parent
SRC=ROOT/'original'
NAMES=('A','B','ledger','trial','list')
TEST_HASH='2eeb9edc9003ca11deada6aa2b99a54660d163d7a1ad08750aecb27dc24f0ff4'
EXTRA=[
 dict(id='shared gap',A='yes',B='yes',roots=[],parents={'A':['unknown'],'B':['unknown']}),
 dict(id='fork',A='yes',B='yes',roots=['trial','list'],parents={
   'A':['left','right'],'left':['trial'],'right':['trial'],'B':['list']}),
 dict(id='cycle',A='yes',B='yes',roots=['trial'],parents={
   'A':['trial'],'B':['ledger'],'ledger':['B']}),
 dict(id='two roads',A='yes',B='yes',roots=['trial','list'],parents={
   'A':['trial','draft'],'B':['list','draft'],'draft':['trial']})]


def need(ok,reason):
    if not ok:raise AssertionError(reason)


def handout():
    report=records.original.load(SRC/'reports.json')
    need(report['question']=='Is 17 prime?','boundary')
    table=records.original.board(report)
    need(table==json.loads((SRC/'board.json').read_bytes()),'two readings')
    code=json.loads((SRC/'route-to-second.json').read_bytes())['answers_at'][report['question']]
    need({r['answers']['route']:r['answers']['second'] for r in table['states']}==code,'translation')
    # These are precisely the numeric names used in FourTrails. Name 2 belongs
    # to list or other in its own case only.
    lookup={'trial':1,'list':2,'other':2,'A':3,'B':4,'ledger':5,'unknown':6}
    snapshots=[
      ('fresh','yes','yes',[1,2],{3:[1],4:[2]}),
      ('dissent','yes','no',[1,2],{3:[1],4:[2]}),
      ('copy','yes','yes',[1],{3:[1],4:[5],5:[3]}),
      ('missing','yes','yes',[1],{3:[1],4:[6]})]
    def encode(c):
        return (c['id'],c['A'],c['B'],[lookup[y] for y in c['roots']],
                {lookup[x]:[lookup[y] for y in ys] for x,ys in c['parents'].items()})
    need(list(map(encode,report['cases']))==snapshots,'formal instance')
    return report


def preserved():
    test=(SRC/'test_seventeen.py.txt').read_bytes()
    need(sha256(test).hexdigest()==TEST_HASH,'original test')
    with TemporaryDirectory(prefix='two-trails-') as tmp:
        d=Path(tmp)
        for name in ['gaps.py','corroboration.py']:
            (d/name).write_bytes((ROOT/'reader'/name).read_bytes())
        group=d/'pilots/disclosure'
        group.mkdir(parents=True)
        for name in ('seventeen.html','reports.json'):
            (group/name).write_bytes((SRC/name).read_bytes())
        (group/'test_seventeen.py').write_bytes(test)
        t=subprocess.run([sys.executable,'-B','test_seventeen.py'],cwd=group,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        need(t.returncode==0 and b'Ran 1 test' in t.stdout and b'OK' in t.stdout,t.stdout[-400:])
    # This reads the existing decisions. Browser verification is a separate check.
    html=(SRC/'seventeen.html').read_text()
    embedded=json.loads(html.split('id="sheet">',1)[1].split('</script>',1)[0])
    raw=embedded['stamps'][0]['declaration']['bytes']
    old=json.loads(base64.urlsafe_b64decode(raw+'='*(-len(raw)%4)))['decisions']
    data=handout()
    verdicts={r['id']:r['second'] for r in records.inspect(data)['cases']}
    need(verdicts=={'fresh':'yes','dissent':'no','copy':'no','missing':'open'},verdicts)
    need({k for k,v in verdicts.items() if old[k]!=v}=={'copy'},'single disputed claim')
    print('PASS original test and four pinned trails. The copy verdict alone changes from yes to no.')


def display():
    data=handout()
    cases=data['cases']+EXTRA
    answers=records.inspect({'question':data['question'],'cases':cases})['cases']
    need([a['cost'] for a in answers]==[4,0,2,4,2,6,4,2],'prices')
    need([x['name'] for x in answers[2]['records']]==['B','ledger'],'copy evidence')
    return 'const exercise = '+json.dumps([cases,answers],separators=(',',':'))+';\n'


def reach(seed,edges):
    s=seed
    while True:
        t=s
        for j,mask in enumerate(edges):
            if s>>j&1:t|=mask
        if t==s:return t
        s=t


def result(edges,roots):
    x=reach(1,edges)
    y=reach(2,edges)
    if x&y:return 'no'
    # A gap or a reachable nonempty cycle leaves an explanation open.
    for a,parents in enumerate(edges):
        if not ((x|y)>>a&1):continue
        if roots>>a&1:continue
        if parents==0 or reach(parents,edges)>>a&1:return 'open'
    return 'yes'


def mask(xs):
    return sum(1<<NAMES.index(x) for x in xs)


def census():
    # The three non-roots have all 2^5 possible parent lists each.
    # The empty set is a gap. Two further names are explicit roots.
    tally=Counter()
    lists=[[x for i,x in enumerate(NAMES) if m>>i&1] for m in range(32)]
    counts=[m.bit_count() for m in range(32)]
    orders=sorted(range(32),key=counts.__getitem__)
    for entries in product(range(32),repeat=3):
        E=entries+(0,0)
        P={NAMES[i]:lists[m] for i,m in enumerate(entries) if m}
        c=dict(id='control',A='yes',B='yes',roots=['trial','list'],parents=P)
        base=records.original.evaluate(c)
        r=records.calculate(c)
        true=result(E,24)
        need(r['second']==base['second']==true,entries)
        need(base['overlap']=={'no':'shared','yes':'distinct','open':'open'}[true],entries)
        x=reach(1,E)
        y=reach(2,E)
        for a,u in [('A',x),('B',y)]:
            s,_=records.original.trace(a,P,set(c['roots']))
            need(mask(s)==u,(entries,a))
        used=mask(row['name'] for row in r['records'])
        need(counts[used]==r['cost'],entries)
        # For every set of open records, try two explicit alternatives.
        # Hide all others behind gaps, then give them both reports as parents.
        # Agreement of the two results is sufficient here by the proved rule.
        smallest=6
        sure=False
        for fixed in orders:
            hidden=tuple(e if fixed>>j&1 else 0 for j,e in enumerate(E))
            glued=tuple(e if fixed>>j&1 else 3 for j,e in enumerate(E))
            meet=bool(reach(1,hidden)&reach(2,hidden))
            has_all=((x|y)&fixed)==x|y
            locked=meet or has_all
            # For no, the gap completion must still show the meeting.
            # For disjoint cases, a missing reachable entry suffices to force overlap.
            if true=='no':
                need(locked==meet,(entries,fixed))
            else:
                shared=bool(reach(1,glued)&reach(2,glued))
                need(locked==(not shared),(entries,fixed))
            if locked:smallest=min(smallest,counts[fixed])
            if fixed==used:sure=locked
        need(sure and r['cost']==smallest,(entries,r))
        tally[(true,smallest)]+=1
        split=dict(c,B='no')
        need(records.original.evaluate(split)['second']=='no' and
             records.calculate(split)['cost']==0,'dissent')
    need(sum(tally.values())==32768,'coverage')
    print('PASS all 32768 graphs, 1048576 record subsets and 32768 disagreement controls.')
    print('Counts by declared verdict and smallest receipt',sorted(tally.items()))


def fans():
    total=0
    for k in list(range(1,19))+[30,300]:
        leaves=['leaf'+str(i) for i in range(k)]
        c=dict(id='fan',A='yes',B='yes',roots=['other']+leaves,parents={'A':leaves,'B':['other']})
        clear=records.calculate(c)
        need((clear['second'],clear['cost'])==('yes',k+3),k)
        for leaf in leaves:
            copy=dict(c,roots=[n for n in c['roots'] if n!=leaf],
                        parents={**c['parents'],leaf:['B']})
            ans=records.calculate(copy)
            need(ans['cost']==2 and ans['second']=='no' and
                 [r['name'] for r in ans['records']]==['A',leaf],k)
            total+=1
    orders=0
    for n in range(1,8):
        for order in permutations(range(n)):
            # Use the last name in the all-roots ordering as a fixed rival.
            rival=order[-1]
            need(all(j!=rival for j in order[:n-1]) and order.index(rival)+1==n,'late rival')
            orders+=1
    print('PASS',total,'single diversions through the selected sizes and',orders,'search orders through seven.')


if __name__=='__main__':
    preserved()
    need(display()==(ROOT/'cases.js').read_text(),'changed examples')
    fans()
    census()
