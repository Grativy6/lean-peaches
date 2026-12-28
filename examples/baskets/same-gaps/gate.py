"""Replay a saved ruling against the question you supply. Leave a rule open with 'ask'."""
from four import *
sys.path.insert(0,str(desk/'the-lost-slip'))
from lostmail import compare_report
models=('line','bend','pair')
edges=('closed','room')
def rule(rows,width,seam,boundary):
    need(all(type(t)is str for t in (rows,width,seam,boundary)),'string fields required')
    need(re.fullmatch(r'[0-9]{1,9}(/[1-9][0-9]{0,8})?',width),'expected an integer or fraction')
    w=Q(width)
    need(0<=w<=5000,'full side out of range')
    need(seam in (*models,'ask')and boundary in (*edges,'ask'),'unknown rule')
    xs=chosen(rows)
    info=report(xs,w)
    limits=dict(line=(info['oneLine']['minimum'],True),bend=(info['oneBend']['infimum'],info['oneBend']['attained']),pair=('0',True))
    cases=[]
    for s in models:
        if seam not in ('ask',s):continue
        price,attained=limits[s]
        for e in edges:
            if boundary not in ('ask',e):continue
            fits=w>Q(price)or(w==Q(price)and attained and e=='closed')
            cases.append(dict(seam=s,boundary=e,threshold=price,closedAtThreshold=attained,fits=fits))
    yes=sum(c['fits'] for c in cases)
    return dict(format='four-gaps/1',field='side-five-square'if rows=='square'else sha(csvfile),rows=rows,side=str(w),
        seam=seam,boundary=boundary,cases=cases,verdict='yes'if yes==len(cases)else 'no'if yes==0 else 'depends')
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('rows','width','seam','boundary'):p.add_argument(k)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        doc=rule(a.rows,a.width,a.seam,a.boundary)
        if a.compare:compare_report(a.compare,doc)
    except (OSError,ValueError,ZeroDivisionError,RecursionError)as e:
        print(json.dumps(dict(error=str(e))))
        sys.exit(2)
    print(json.dumps(doc,indent=2))
    sys.exit(dict(yes=0,no=1,depends=3)[doc['verdict']])
