"""Review the saved observations, and optionally compare a newly captured run.
No build tools needed. Matching records do not authenticate their issuer.
"""
import argparse,base64,copy,hashlib,itertools,json,re
from pathlib import Path
from experiment import REVS, CASES, INPUTS
from verify import ROOT, require
DATA=ROOT/'examples/builds.json'

def distinct(pairs):
    result={}
    for k,v in pairs:
        require(k not in result,'duplicate key '+k)
        result[k]=v
    return result

def load(b):
    return json.loads(b,object_pairs_hook=distinct,parse_constant=lambda x:require(False,x))

def bytes_of(s):
    b=base64.b64decode(s,validate=True)
    require(base64.b64encode(b).decode()==s,'base64')
    return b

def sha(x):return hashlib.sha256(x).hexdigest()

def group(xs):
    unique=[]
    for x in xs:
        if x not in unique:unique.append(x)
    return [unique.index(x) for x in xs]

def classify(observed,table):
    """Only use nonempty/unique on an already justified admissible table."""
    options={v for k,v in table if k==observed}
    if not options:return 'outside'
    if len(options)>1:return 'open'
    return next(iter(options))

def columns(j):
    require(j['schema']=='which-reader/1' and j['revisions']==REVS,'edition')
    require(j['setup']['commands']==[list(q) for q in CASES] and
            j['setup']['inputs']==INPUTS and j['setup']['profiles']==['dev','release'],'inputs')
    require(len(j['builds'])==6 and len(j['source_files'])==3,'row count')
    inputs=[bytes_of(v) for v in j['fixtures_b64']]
    require(len(inputs)==2 and load(inputs[0])['inputs']==['2','7','-1','10'],'fixtures')
    src=j['source_files']
    require(src[1]==src[2] and set(src[0])==set(src[1]) and
            [key for key in src[0] if src[0][key]!=src[1][key]]==['reader/src/change.rs'],'source comparison')
    out={k:[] for k,*_ in CASES}
    images=[]
    for i,b in enumerate(j['builds']):
        r,profile=divmod(i,2)
        require(type(b['revision']) is int and b['revision']==r and b['profile']==('dev','release')[profile],'assignment')
        require(re.fullmatch(r'[0-9a-f]{64}',b['main_sha256']) and type(b['length']) is int and b['length']>0,'image label')
        images.append((b['main_sha256'],b['length']))
        require(set(b['events'])==set(out),'event inventory')
        for k,argv,t,status in CASES:
            e=b['events'][k]
            require(e['request_sha256']==sha(inputs[t]) and e['main_sha256']==b['main_sha256'],'launch record')
            o,err=bytes_of(e['stdout_b64']),bytes_of(e['stderr_b64'])
            require(type(e['status']) is int and e['status']==status and (not err if status==0 else not o),'exit status')
            out[k].append((o,err))
            if k=='control':
                prefix=b'docs/chapters/' if r else b''
                require(err==b'Unknown edit for row.bundles: unknown-field. See '+prefix+
                             b'CHANGES.md for the fields on this ticket.\n','control')
                continue
            doc=load(o)
            if k=='edit':
                name='checkpoints/changes.sources.sha256'
                require(doc['implementation']==dict(file=name,sha256='sha256:'+src[r][name]),'edit subject')
                require(doc['after']['request']['derivation']['implementation']==doc['implementation'],'derived subject')
                require(doc['parent_request_sha256']=='sha256:'+sha(inputs[0]),'input link')
                require(doc['before']['request']==load(inputs[0]),'before')
                require([int(doc[x]['work']['reading']) for x in ('before','after')]==[4,3],'operation')
            if k=='info':
                require(doc['checker_subject']=='sha256:'+src[r]['checkpoints/named-receipts.sources.sha256'],'info subject')
                require(doc['receipt_sha256']=='sha256:'+sha(inputs[1]),'info link')
    result={'Edition':group([b['revision'] for b in j['builds']]),
            'Profile':group([b['profile'] for b in j['builds']]),
            'Image':group(images),'Warning':group(out['control']),
            'Edit':group(out['edit']),'Info':group(out['info'])}
    require(result['Image']==[0,1,2,3,2,3] and
            all(type(b['class']) is int and b['class']==result['Image'][i] for i,b in enumerate(j['builds'])),'class mismatch')
    require(result['Edit']==result['Info']==[0]*6 and result['Warning']==[0,0,1,1,1,1],'partition')
    return result

def brute(target,seen,observer):
    """Enumerate assignments on distinct (receipt, sensor) pairs, stopping at first fit."""
    keys=list(zip(seen,observer))
    idx=group(keys)
    for k in range(len(target)+1):
        for colors in itertools.product(range(k),repeat=len(set(keys))):
            facts=[(r,colors[c]) for r,c in zip(seen,idx)]
            if len(set(zip(facts,target)))==len(set(facts)):return k
    return None

def formula(target,seen,observer):
    pairs=list(zip(seen,observer))
    if any(len({a for a,k in zip(target,pairs) if k==z})>1 for z in pairs):return None
    return max((len({a for a,k in zip(target,seen) if k==r}) for r in set(seen)),default=0)

def test_bound():
    count=0
    for n in range(4):
        vectors=list(itertools.product(range(3),repeat=n))
        for t,s,w in itertools.product(vectors,repeat=3):
            require(brute(t,s,w)==formula(t,s,w),(t,s,w))
            count+=1
    print('PASS exact tag search, 0 to 3 histories with three-valued answers, receipts and sensors.',count,'instances')

def faults(data):
    def edited(path,value):
        bad=copy.deepcopy(data)
        x=bad
        for key in path[:-1]:x=x[key]
        x[path[-1]]=value
        try:columns(bad)
        except ValueError:return
        raise ValueError(('missed fault',path))
    for col,val in [('class',3),('revision',1),('profile','release'),('main_sha256','1'*64)]:
        edited(['builds',0,col],val)
    for field,val in [('status',1),('request_sha256','0'*64),('main_sha256','2'*64),('stderr_b64','ZQ==')]:
        edited(['builds',0,'events','edit',field],val)
    edited(['builds',3,'events','control','stderr_b64'],data['builds'][0]['events']['control']['stderr_b64'])
    edited(['builds',1,'events','info','stdout_b64'],base64.b64encode(bytes_of(data['builds'][1]['events']['info']['stdout_b64'])+b' ').decode())
    try:load(b'{"class":2,"class":3}')
    except ValueError:pass
    else:raise ValueError('duplicate')
    print('PASS 10 changed examples and a duplicate key rejected')

def test_document(data):
    cols=columns(data)
    for k,v in cols.items():print(k,*v)
    for name in ('edit','info'):
        one=bytes_of(data['builds'][0]['events'][name]['stdout_b64'])
        print('Identical output',name,len(one),'bytes',sha(one))
    print('PASS 6 observed builds, 18 launches. The file records the host comparison, not executable replicas.')
    lookup=list(zip(cols['Image'],cols['Edition']))
    require([classify(x,lookup) for x in range(5)]==[0,0,'open','open','outside'],'decisions')
    require(formula(cols['Edition'],cols['Edit'],cols['Image']) is None,'impossible')
    require(formula(cols['Edition'],cols['Image'],range(6))==2,'extra')
    print('PASS image to commit at images 0 to 4. Certified under assumptions, certified, open, open, outside.')
    faults(data)
    return cols

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--compare',type=Path)
    args=parser.parse_args()
    original=load(DATA.read_bytes())
    v=test_document(original)
    if args.compare:
        run=load(args.compare.read_bytes())
        require(test_document(run)==v,'different partition')
        for key in ['revisions','source_files','fixtures_b64']:require(run[key]==original[key],key)
        for x,y in zip(original['builds'],run['builds']):
            for k in x['events']:
                for field in ('stdout_b64','stderr_b64'):
                    require(x['events'][k][field]==y['events'][k][field],field)
        print('PASS identical commands, sources, fixtures, outputs and class structure.')
        print('Same recorded main-file digests',sum(x['main_sha256']==y['main_sha256'] for x,y in zip(original['builds'],run['builds'])),'of 6')
    test_bound()
