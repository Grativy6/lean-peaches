"""Recheck an invoice disagreement grid locally. Source bytes stay with the reviewer."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import tools,parse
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
    require(2<=len(rows)<=18,'Use 1 to 17 complete item rows')
    require(3<=len(headers)<=66 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 64 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values)
           for j in range(1,len(headers)-1)]
    return ' '.join([str(len(values))]+masks)

def generate(line,raw,exes):
    if raw is not None:line=grid(raw)
    parse(line)
    request=' '.join(line.split())
    rows=trials(exes,[request])
    answer=rows[0][1]
    parts=answer.split()
    files=sources(rows)
    if parts[0]=='match':
        proof='The named first matching quote agrees on every line in the supplied grid.'
        finding={'all_matching_quotes':list(map(int,parts[1:]))}
    else:
        cost,mask,ties,*slots=map(int,parts[1:])
        proof='These lines form a smallest conflict in the supplied grid. Every shorter view has a supporting quote.'
        finding={'smallest_size':cost,'number_of_ties':ties,
                 'selected_lines':[k+1 for k in range(int(request.split()[0])) if mask>>k&1],
                 'quote_after_each_deletion':slots}
    base=['verify.py','check.py','certify.py','crosscheck.py','rust/invoice.rs','rust/branches.rs']
    for folder in ['common','lean','rocq']:
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'no-shorter-list/1','grid':request,'result':answer,'bounded_search':finding,
          'source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'formal_claim':proof,
          'proof_nodes':[{'line_mask':mask,'supporting_quote':q+1} for mask,q in rows[0][2].items()],
          'scope':'Price translation, full lists of matches, tie counts and tie order are executable checks. The proof is about the submitted disagreement grid. Completeness, authority and line alignment are outside this record.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['result.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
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
    src.add_argument('--table',type=Path,help='UTF-8 tab-separated source with amounts')
    src.add_argument('--grid',help='Number of lines followed by disagreement words, e.g. "3 100 010 001"')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Write a receipt into a new folder')
    dest.add_argument('--compare',type=Path,help='Require the existing receipt to match the supplied input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.table is not None:
        with args.table.open('rb') as f:raw=f.read(262145)
        grid(raw)
    else:parse(args.grid)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(args.grid,raw,tools(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.table:require(digest(args.table)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['result.json'])
    print('The proof establishes the following claim.',receipt['formal_claim'])
    print('The bounded search returned',json.dumps(receipt['bounded_search']))
    print('Lower-bound proof nodes',len(receipt['proof_nodes']))
    print(receipt['scope'])
if __name__=='__main__':main()
