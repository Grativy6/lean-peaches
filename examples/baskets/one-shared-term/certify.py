"""Compare common and freely varying hidden terms using a pre-redacted sheet."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import parse,programs
from crosscheck import trials,sources,prepare,replay
from verify import ROOT,common,digest,require

def cents(x):
    require(re.fullmatch(r'(?:0|[1-9][0-9]{0,8})(?:\.[0-9]{1,2})?',x),
            'Expected a nonnegative amount with at most 9 whole digits and 2 decimals')
    a,_,b=x.partition('.')
    return int(a)*100+int(b.ljust(2,'0'))

def grid(raw):
    require(len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    headers=rows[0]
    require(1<=len(rows)<=18,'Use at most 17 complete visible item rows')
    require(3<=len(headers)<=66 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 64 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    return ' '.join([str(len(values))]+masks)

def public_request(text):
    t,words=parse(text)
    require(len(words)>0,'At least one quote required')
    return t,words

def generate(line,raw,exes):
    if raw is not None:line=grid(raw)
    t,words=public_request(line)
    request=' '.join(line.split())
    rows=trials(exes,[request])
    _,(a,z,f,g,_),_,answer,nodes=rows[0]
    parts=answer.split()
    require(parts[0]=='conflict','missing support witness')
    u,mask,_,*lost=map(int,parts[1:])
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','survey.py','rust/invoice.rs','rust/branches.rs','rust/group.rs','rust/compare.rs']
    for folder in ['common','lean','rocq']:
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'common-terms/1','visible_grid':request,'visible_lines':t,'quotes':len(words),
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'visibly_eliminated':[i+1 for i in f[:a]],'visibly_matching':[i+1 for i in f[a:]],
          'position_in_grouped_order':[i+1 for i in g],
          'u':u,'z':z,'whole_match_possible':z>0,'largest_free_size':u+z,
          'shared_sizes':sorted({1} if z else {1,u}),
          'supporting_visible_lines':[i+1 for i in range(t) if mask>>i&1],
          'minimum_core_evidence':[{'line_mask':seen,'original_quote':f[i]+1} for seen,i in nodes.items()],
          'formal_claim':'At positive h, a full match is possible in both models iff z is positive. Free minima are 1 through u + min(h,z). A shared minimum is 1 or, when z is zero, u.',
          'scope':'Compare independent hidden flags with one flag per hidden line shared across quotes. Neither assumption is certified by the public sheet. No hidden amount or count is stored.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['profile.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def evaluate(meta,h):
    require(h>=1,'The profile applies to a positive count.')
    free=list(range(1,1+meta['u']+min(h,meta['z'])))
    return meta['z']>0,free,meta['shared_sizes']

def compare(folder,files):
    for name,b in files.items():
        require((folder/name).read_bytes()==b,'Different request, proof or kit at '+name)

def export(folder,files):
    folder.mkdir(exist_ok=False)
    for name,b in files.items():
        with (folder/name).open('xb') as out:out.write(b)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    src=parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--visible-tsv',type=Path,help='Pre-redacted UTF-8 prices. Omit every private row.')
    src.add_argument('--visible',help='Visible line count and public mismatch words, e.g. "3 100 010 001"')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Write a receipt into a new folder')
    dest.add_argument('--compare',type=Path,help='Require the existing receipt to match the supplied input')
    parser.add_argument('--hidden',type=int,help='Optionally evaluate the same universal receipt at a positive count')
    args=parser.parse_args()
    if args.hidden is not None:require(args.hidden>0,'Specify a positive hidden count')
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.visible_tsv is not None:
        with args.visible_tsv.open('rb') as f:raw=f.read(262145)
        grid(raw)
    else:public_request(args.visible)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(args.visible,raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.visible_tsv:require(digest(args.visible_tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['profile.json'])
    print(receipt['formal_claim'])
    print('u =',receipt['u'],' z =',receipt['z'])
    print('A full match is possible.' if receipt['z'] else 'All listed quotes visibly disagree.')
    if args.hidden is not None:
        _,free,tied=evaluate(receipt,args.hidden)
        print('With',args.hidden,'hidden items, free sizes',free,'and common sizes',tied)
        print('Same outcomes.' if free==tied else 'Excluded by sharing',sorted(set(free)-set(tied)))
    print(receipt['scope'])
if __name__=='__main__':main()
