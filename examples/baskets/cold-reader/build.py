"""Build the offline reader using captured rows. A refresh refuses to replace changed work."""
from pathlib import Path
import decisions,json
root=Path(__file__).resolve().parent
def read(f):return json.loads((root/f).read_bytes())
def payload():
    packets=read('results/pilot01.json')['readers']
    sample={};cases={}
    for k,r in packets.items():
        lines=(root/'returns'/(k+'.txt')).read_text().splitlines()
        notes=(root/'packets'/(k+'.txt')).read_text().split('\n\n')
        for item in r['rows'][:12]:
            t=item['id']
            assert t not in sample or sample[t]['block']==r['block']
            obj=sample.setdefault(t,{'block':r['block'],'gold':item['expected']})
            obj[r['arm']]=dict(packet=k,row=next(l for l in lines if l.startswith(t+' ')),
                                note=next(l for l in notes if l.startswith(t+' ')))
    batches=read('results/storage.json')
    for b,v in batches.items():
        for t in v.pop('tickets'):
            cases[t['ticket']]=dict(prior=t['prior'],source=t['items'])
    usage={m:{}for m in ['fixed','pool','flag']}
    for v in read('results/pilot03.json').values():
        mode=v['mode'];usage[mode][v['block']]=v['used']
        for it in v['rows']:
            if it['id'][-1]=='P':
                t=it['id'][:-1]
                cases[t][mode]=dict(full=it['full'],returned=it['returned'],kept=v['keep'][t])
    assert len(sample)==48 and len(cases)==24
    return dict(samples=sample,cases=cases,batches=batches,usage=usage,summaries=decisions.calculate())
if __name__=='__main__':
    app=(root/'reader/lab.in').read_text()
    rows=json.dumps(payload(),separators=(',',':')).replace('<',r'\u003c').replace('>',r'\u003e').replace('&',r'\u0026')
    out=root/'index.html'
    text=app.replace('__PAYLOAD__',rows)
    if out.exists():
        if out.read_text()!=text:raise ValueError('Current study and display differ')
    else:
        with out.open('x',encoding='utf8',newline='\n')as f:f.write(text)
    print('PASS display',len(text.encode()),'bytes')
