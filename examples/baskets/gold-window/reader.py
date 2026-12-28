"""Replay the proposed question before comparing it with the earlier commitment."""
from pathlib import Path
from functools import lru_cache
import argparse,sys,json
from fusion import trace
def need(x,k):
    if not x:raise ValueError(k)
labels={'B106':'occupied','B107':'count','B108':'directions'}
scales=(1,3,6,10,17,42,87,100,1000,10000)
def strict(b):
    def unique(xs):
        out={}
        for k,v in xs:
            need(k not in out,'duplicate field');out[k]=v
        return out
    need(len(b)<=2048,'length')
    return json.loads(b.decode('utf-8'),object_pairs_hook=unique)
def load(f):
    with f.open('rb')as g:return strict(g.read(2049))
def subject(q):
    need(type(q)is dict and set(q)=={'version','basket','scale','horizon','filter','start'},'question fields')
    key=q['basket'];scale=q['scale']
    need(type(key)is str and key in labels and q['filter']==labels[key],'shell convention')
    need(type(scale)is int and scale in scales,'scale')
    need(q['version']=='gold-rainbow-1'and type(q['horizon'])is int and q['horizon']==65535 and type(q['start'])is int and q['start']==1,'limits or version')
    return key,scale
@lru_cache(None)
def reply(key,scale):
    return trace(int(key[1:]),scale)[1]
def actual(q):
    d=reply(*subject(q))
    return dict(question=q,first=d['first'],duplicates=d['duplicates'],unique=d['kept'])
def inspect(q,r):
    expected=subject(q)
    need(type(r)is dict and 'question'in r,'report fields')
    proposal=subject(r['question'])
    pack=lambda v:json.dumps(v,separators=(',',':'),sort_keys=True)
    need(pack(r)==pack(actual(r['question'])),'arithmetic, positions or count disagrees')
    need(expected==proposal,'correct result for a different question')
    x=r['first']
    return f"PASS {expected[0]} at scale {expected[1]}, first {x['left']} and {x['right']}, {r['unique']} distinct reports."
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--against',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    a=p.parse_args()
    try:print(inspect(load(a.against),load(a.report)))
    except (ValueError,OverflowError,OSError,RecursionError)as e:
        print('REJECT',e,file=sys.stderr);sys.exit(2)
