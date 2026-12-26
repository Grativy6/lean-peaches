"""Verify a proposed working copy against an independent public table and grouping."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import build,decode
from crosscheck import trials,sources,prepare,replay,parse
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


def request(raw,groups,keep):
    t,*words=grid(raw).split()
    labels=groups.split(',')
    require(len(words)==len(labels) and all(re.fullmatch('[1-9][0-9]?',x) for x in labels),'One group per quote')
    require(not re.search(r'\s',keep),'Separate IDs only with commas')
    line=' '.join([t,keep]+[g+':'+w for g,w in zip(labels,words,strict=True)])
    parse(line)
    return line

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,values,groups,choice=parse(line)
    rows=trials(exes,[line])
    answer=rows[0][1]
    best,links,kind,reason=decode(answer)
    actual=best if choice is None else choice
    files=sources(rows)
    base=['verify.py','check.py','certify.py','crosscheck.py','survey.py','rust/keep.rs']
    for folder in ('common','lean','rocq','proof'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'review-copy/1','request':line,'result':answer,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'groups':[g+1 for g in groups],'proposed':[i+1 for i in actual],
          'minimum_size':len(best),'one_smallest_copy':[i+1 for i in best],
          'replacement_per_original':[i+1 for i in links],
          'verdict':kind,'formal_claim':{
           'smallest':'The proposed copy is smallest and preserves every yes-or-no match.',
           'extra':'The proposed copy preserves every yes-or-no match. A smaller copy works.',
           'gap':'An admitted completion and view have a match in the original, none in the proposed copy.'}[kind],
          'scope':'At least one hidden item. Quotes in each declared group must share each hidden agreement flag. This does not preserve supplier names, prices, authority or provenance.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    if kind=='gap':
        i,mask,g=reason
        meta['hypothetical_review']={'original_quote':i,
            'visible_lines':[k+1 for k in range(t) if mask>>k&1],
            'also_show_one_hidden_line_matching_only_group':g,
            'meaning':'This distinguishes the two copies. It does not report a real private price.'}
    files['copy.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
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
    src=parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--visible-tsv',type=Path,help='Only visible items. Never include the private prices.')
    src.add_argument('--case',help='Direct flags, e.g. "2 1,2 1:10 1:01 1:11 2:10"')
    parser.add_argument('--groups',help='Required with TSV. One comma-separated group ID per quote.')
    parser.add_argument('--keep',help='With TSV, comma-separated quote positions or - for an empty copy. Defaults to best.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.visible_tsv is not None:
        require(args.groups is not None,'Please declare the group IDs.')
        with args.visible_tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.groups,'best' if args.keep is None else args.keep)
    else:
        require(args.groups is None and args.keep is None,'Provide groups and selection within the flag case.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,[build(d,k) for k in [0,3]])
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.visible_tsv:require(digest(args.visible_tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['copy.json'])
    print(receipt['formal_claim'])
    print('Smallest example',receipt['one_smallest_copy'])
    if 'hypothetical_review' in receipt:print(receipt['hypothetical_review'])
    print(receipt['scope'])

if __name__=='__main__':main()
