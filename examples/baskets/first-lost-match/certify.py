"""Certify where the first lost match is possible in a proposed quote list."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import costs,read_case
from crosscheck import trials,sources,prepare,replay,programs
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
    require(1<=len(rows)<=17,'Use at most 16 complete visible item rows')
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
    read_case(line)
    return line

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,values,groups,choice=read_case(line)
    rows=trials(exes,[line])
    answer=rows[0][1]
    first=costs(line,answer)
    files=sources(rows)
    base=['verify.py','check.py','certify.py','crosscheck.py','survey.py']
    for folder in ('common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'first-lost-match/1','request':line,'result':answer,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'groups':[g+1 for g in groups],'proposed':[i+1 for i in choice],
          'earliest':None if first is None else first[0],
          'verdict':'stable' if first is None else 'possible_loss',
          'formal_claim':('This copy preserves every yes-or-no match for all allowed reviews.' if first is None else
                          f'The shortest review that can lose a match has {first[0]} item(s).'),
          'scope':'At least one hidden item. Same-group quotes must agree on every hidden match flag. Actual hidden values, identities, document completeness and the grouping itself are outside this test.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    if first is not None:
        k,i,mask=first
        meta['hypothetical_review']={'original_quote':i,
            'visible_lines':[j+1 for j in range(t) if mask>>j&1],
            'include_first_hidden_line':bool(mask>>t),
            'example_hidden_flags_match_only_group':groups[i-1]+1,
            'shorter_reviews':'none exist' if k==0 else 'all safe in this scope',
            'meaning':'The example assigns all hidden matches to this group. Only the listed items enter the review.'}
    files['review.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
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
    src.add_argument('--case',help='Direct flags, e.g. "2 1,2,3 1:10 1:01 2:00 1:00"')
    parser.add_argument('--groups',help='Required with TSV. One comma-separated group ID per quote.')
    parser.add_argument('--keep',help='Required with TSV. Comma-separated quote positions or - for an empty copy.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.visible_tsv is not None:
        require(args.groups is not None and args.keep is not None,'Declare groups and the proposed copy.')
        with args.visible_tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.groups,args.keep)
    else:
        require(args.groups is None and args.keep is None,'Provide groups and selection within the flag case.')
        line=args.case
        read_case(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.visible_tsv:require(digest(args.visible_tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['review.json'])
    print(receipt['formal_claim'])
    if 'hypothetical_review' in receipt:print(receipt['hypothetical_review'])
    print(receipt['scope'])

if __name__=='__main__':main()
