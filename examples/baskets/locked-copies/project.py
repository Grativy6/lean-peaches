"""Translate one supplied MatchRows comparison file, keeping every duplicate in file order."""
import re
from verify import require
from check import names,call

def project(raw):
    require(type(raw) is bytes and len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    header,*data=rows
    require(2<=len(header)<=19 and header[:2]==['Kind','ID'],'Use Kind, ID and up to 17 rival columns')
    require(len(data)<=383 and all(len(r)==len(header) for r in data),'Use complete tab-separated rows')
    require(all(r[0] in ('Line','Match') for r in data),'Use Line or Match in the first column')
    for labels in [header,[r[1] for r in data]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    require(all(x in ('0','1') for r in data for x in r[2:]),'Use 1 and 0 for every choice')
    groups=[[],[]]
    for r in data:
        mask=sum(int(x)<<i for i,x in enumerate(r[2:]))
        groups[r[0]=='Match'].append(mask)
    d,rows=groups
    m=len(header)-2
    require(len(d)<=63 and len(rows)<=320,'Use at most 63 lines and 320 matches')
    require(len(d)>=2,'Need at least two lines')
    u=0
    for g in d:u|=g
    for i,g in enumerate(d):
        for j,s in enumerate(d):
            if i!=j:
                require(g&s!=g,'Redundant rule')
                require(g|s==u,'A pair of lines misses an involved name')
    hits=[s for s in range(1<<m) if s.bit_count()<=2 and all(s&q for q in d)]
    required=[s for s in hits if not any(t!=s and t&s==t for t in hits)]
    require(len(required)<=136,'Too many required projections')
    extra=len(required)+1
    lookup={s:i for i,s in enumerate(required,1)}
    kinds=[0 if not all(v&r for r in d) else lookup.get(v&u,extra) for v in rows]
    return dict(rivals=m,lines=d,records=rows,area=u,obligations=required,kinds=kinds)

def compare_projection(src,exe):
    line=' '.join(map(str,['audit',src['rivals'],names(src['lines']),*src['records']]))
    parts=call(exe,[line])[0].split()
    require(len(parts)==19 and parts[0]=='area' and parts[10]=='rows','Previous reader shape')
    need=src['obligations']
    points=[i if i in src['kinds'] else 0 for i in range(1,len(need)+1)]
    slots=[src['kinds'].index(i)+1 if i else 0 for i in points]
    require(int(parts[1])==src['area'] and parts[11]==names(need),'Previous projections')
    require(parts[14]==names(slots),'Previous pointers')
    require(parts[16]==names([s for s,pos in zip(need,slots) if not pos]),'Previous absences')
    require(parts[18]==names([i+1 for i,x in enumerate(src['kinds']) if not x]),'Previous conflicts')
    return parts[12]
