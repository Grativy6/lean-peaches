"""Regenerate a total-first receipt from your own count file."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,query
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=4096,'Provide up to 4096 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    names=['width','sizes','deadlines','group','index']
    require(len(lines)==5 and all(s.startswith(name+',') for s,name in zip(lines,names)),
            'Use width, sizes, deadlines, group and index as row labels in that order')
    fields=[s.split(',',1)[1] for s in lines]
    require(all(x and all(c in '0123456789,' for c in x) for x in fields),'Unsigned decimal CSV entries')
    line='first '+' '.join(fields)
    return query(*parse(line))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','stop.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'total-first/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Group and local index start at zero. Prefixes run left to right. A dash denotes an empty bit string.',
            'premise':'One shared prefix per nonempty group. Read the prefix by the group deadline. The codebook and ordering are shared in advance.',
            'checks':'Minimum width or infeasibility for all widths, requested price, code and packet on success, and capacity contradiction on refusal.',
            'boundary':'Only the declared prefix is identical across a group. Anyone receiving the whole message can recover its ledger number. Group labels, delivery, timing and authority are external.',
            'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
            'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['review.json']=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def compare(folder,files):
    for name,b in files.items():
        require((folder/name).read_bytes()==b,'Different request, proof or kit at '+name)

def export(folder,files):
    folder.mkdir(exist_ok=False)
    for name,b in files.items():
        with (folder/name).open('xb') as out:out.write(b)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts',type=Path,help='Five CSV rows for width, sizes, deadlines, group and zero-based index')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.counts.open('rb') as f:raw=f.read(4097)
    request(raw)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        require(digest(args.counts)==sha256(raw).hexdigest(),'Counts changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Input',m['origin'])
    print('Minimum width',m['minimum'] if m['minimum'] is not None else 'never','Cutoff',m['cut'])
    print('Requested',m['status'],m['bill'],'of',m['available'],'slots')
    if m['status']=='fit':
        print('Prefix',m['prefix'],'suffix',m['suffix'],'packet',m['packet'])
        print('Read',m['trace'])
    print(m['boundary'])

if __name__=='__main__':main()
