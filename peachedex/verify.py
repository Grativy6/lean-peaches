"""Peachédex edition check. Python 3.11+ standard library. No network or changes."""
from pathlib import Path
from functools import lru_cache
from urllib.parse import urlsplit,unquote
from html.parser import HTMLParser
from graphlib import TopologicalSorter,CycleError
import re,hashlib,json,collections,sys,os
ROOT=Path(__file__).resolve().parent
def check(x,c):
 if not x:raise ValueError(c)
@lru_cache(None)
def src(k):
 path=(ROOT/k).resolve()
 check(ROOT.parent in path.parents and path.is_file(),k)
 return path.read_bytes()
def read(k):return json.loads(src(k))
def digest(k):return hashlib.sha256(src(k)).hexdigest()
@lru_cache(None)
def lines(k):return src(k).decode('utf8').splitlines()
def graph(nodes,pairs):
 P={n:set()for n in nodes}
 for u,v in pairs:
  check(u in P and v in P and u!=v,('invalid edge',u,v))
  P[v].add(u)
 order=list(TopologicalSorter(P).static_order())
 paths={}; longest={}
 for n in order:
  paths[n]=set().union(*(paths[m]|{m} for m in P[n]))
  longest[n]=max([longest[m]+[n]for m in P[n]]or[[n]],key=len)
 return paths,max(longest.values(),key=len)
def artifact(a,d):
 k=a['path']
 check(k.startswith(('../examples/','../checkpoints/','../CleanPeaches/','companions/')) and '\\' not in k and digest(k)==a['sha256'],k)
 if k.startswith('../'):
  repo='lean-peaches';item=k[3:]
 else:
  raw=read('companions/manifest.json')[k.removeprefix('companions/')]['upstream']
  repo,item=raw.split('/',1)
 # Nested studies can be published later than their parent directory.
 roots=((c['experiment']['path'].rsplit('/',1)[0]+'/',c['revision']) for c in d['cards'] if c.get('revision'))
 # The eight distinct experiment entrances share one proof library.
 if k.startswith('../examples/crab-apples/forward/chords/'):
  roots=list(roots)+[('../examples/crab-apples/forward/chords/',d['basketEdition']['numericalRevision'])]
 if k.startswith('../examples/baskets/gold-window/'):
  roots=list(roots)+[('../examples/baskets/gold-window/',d['basketEdition']['revision'])]
 _,rev=max(((p,v)for p,v in roots if k.startswith(p)),key=lambda pair:len(pair[0]),default=('',d['register']['pins'][repo]))
 check(a['url']=='https://github.com/Grativy6/'+repo+'/blob/'+rev+'/'+item,k)
 if a.get('line'):
  n=a['line']
  check(1<=n<=len(lines(k))and a['permalink']==a['url']+'#L'+str(n),k)
  if 'quote' in a:check('\n'.join(lines(k)[n-1:]).find(a['quote']) in range(len(lines(k)[n-1])),(k,n))
  if 'name' in a:check(a['name'] in lines(k)[n-1] and a['statement'].strip(),(a['name'],k,n))
def validate(d,render=True):
 Q=d['cards'];R=d['edges'];ids=set(x['id']for x in Q)
 check(len(ids)==len(Q)==d['register']['count'],'duplicate or missing ID')
 check(151 in ids and next(c for c in Q if c['id']==151)['title']=='Free to Open','lost existing ID')
 check(len(set(c['experiment']['path']for c in Q))==len(Q)==len(set(c['experiment']['sha256']for c in Q)),'duplicate primary')
 check(set(d['families'])=={q['family']for q in Q},'empty or missing family')
 check(len({e['id']for e in R})==len(R),'duplicate connection')
 check(not re.search(r'file:///|/mnt/[hd]/|[HCD]:[/\\]',json.dumps(d)),'private path in catalog')
 graphmap=set()
 for e in R:
  k=e['kind'];a=e['from'];b=e['to']
  check(k in d['relationshipKinds'] and a!=b and a in ids and b in ids and e['id']==f'{k}-{a}-{b}' and e['why'] and e['scope'],e['id'])
  if k in ('math','history'):
   artifact(e['locator'],d);check('quote' in e['locator'],e)
   if k=='history':check(e.get('date'),e)
  if k=='proof':
   graphmap.add((a,b))
  if k=='analogy':check(not any(x['kind']==k and x['to']==a and x['from']==b for x in R),e['id'])
 for c in Q:
  i=c['id'];stub=f'guide/{i:03}'
  check(0<c['first']<=c['depth']<=5 and c['types'] and c['family']in d['families'],i)
  check(all(c[t]for t in ('title','claim','limit','question','move','plain','why','effort','next','record','guide','project')),i)
  check(isinstance(c['open'],bool) and c['publication'].startswith(('Public','Published')),i)
  if c['kind']in('Lean','Mixed','Lean + Rocq'):check(c['proof'] and c['proof']['name'],i)
  if c['kind']=='Lean + Rocq':
   for suffix in ('.v','.terms'):
    check(any(a['path'].endswith(suffix) and a.get('quote') and a.get('line') for a in c['companions']),i)
  if c.get('practice'):
   a=c['practice'];check(a['reason'] and 0<=a['correct']<len(a['options']),i)
  for a in [c['experiment'],c['proof'],c['record'],c['guide'],c['credit'].get('location'),*c['companions']]:
   if a:artifact(a,d)
  if render:
   check(c['claim']in src(stub+'.md').decode('utf8'),stub)
 for w in d['walks']:
  check(len(w['ids'])==len(set(w['ids']))==len(w['steps'])and set(w['ids'])<=ids,w['title'])
  for u,v in zip(w['ids'],w['ids'][1:]):check(any(e['kind']=='reading'and (e['from'],e['to'])==(u,v) for e in R),w)
 for s in d['scopes']:graph(ids,s['steps'])
 graph(ids,[(e['from'],e['to'])for e in R if e['kind']=='history'])
 return graph(ids,graphmap)
def evidence(d,page):
 z=read('data/declarations.json');nodes=z['nodes'];S=z['sourceRoot']+'/';rs=z['records'];assignment=read('data/assignments.json')
 check(len({(x[2],x[1])for x in nodes})==len(nodes),'duplicate named node')
 check(sum(v is not None for v in assignment.values())==d['termAudit']['locatedBatches'],'batch assignments')
 owner=collections.defaultdict(set)
 for fname,v in assignment.items():
  if v:
   for n in read(S+fname)['axioms']:owner[v].add(n)
 for i,n,f,l in nodes:
  check(n.split('.')[-1]in lines(S+f)[l-1] and n in owner[i],(i,n,f,l))
 adj=collections.defaultdict(set);hits=collections.defaultdict(set);joint=collections.defaultdict(set);decls={};direct=set()
 for idx,node in enumerate(nodes):decls[tuple(node)]=idx
 allows={r:set(read(S+r)['axioms']) for r in rs}
 for a,b,k in z['links']:
  u,c,f,l=nodes[a];v,n,g,m=nodes[b];r=rs[k]
  check(assignment[r]==v and n in allows[r] and a!=b,(k,n))
  adj[b].add(a)
  if u!=v:
   direct.add((u,v));hits[u,v].add((c,n,f,l,g,m,r));joint[b].add(u)
 path=d['termAudit']['walk'];pairs=set()
 for e in d['edges']:
  if e['kind']!='proof':continue
  u,v=e['from'],e['to'];pairs.add((u,v))
  check(len(hits[u,v])==e['count']>0 and e['examples'] and all(tuple(r)in hits[u,v] for r in e['examples']),e['id'])
 check(pairs==direct and len(direct)==d['termAudit']['groups'],'proof projections')
 check(sum(len(v)for v in hits.values())==d['termAudit']['uses'],'use count')
 # Separate the number of different endpoints from longest page-changing paths.
 order=list(TopologicalSorter(adj).static_order());arrived={};weight={};ends=set()
 for j in order:
  v=nodes[j][0]
  arrived[j]=set().union(*(arrived[h]|{nodes[h][0]}for h in adj[j]))
  ends.update((i,v) for i in arrived[j] if i!=v)
  weight[j]=max([0]+[weight[h]+(nodes[h][0]!=v) for h in adj[j]])
 check(max(weight.values())==path['pageChanges'],'maximal trail')
 check(len(page[1])==len(path['pagePath']) and all((a,b)in direct for a,b in zip(path['pagePath'],path['pagePath'][1:])),'projected path')
 steps=[decls[q['id'],q['decl'],q['file'],q['line']]for q in path['steps']]
 check(all(a in adj[b] for a,b in zip(steps,steps[1:])),'unearned step')
 check(sum(nodes[a][0]!=nodes[b][0] for a,b in zip(steps,steps[1:]))==path['pageChanges'],'hops')
 check(sum(len(v)>1 for v in joint.values())==path['joins'],'joins')
 joinrows=read(path['joinFile']);check(len(joinrows)==path['joins'] and path['fanIn']in joinrows,'missing join')
 for t in joinrows:
  v=decls[tuple(t['result'])]
  check({decls[tuple(u)]for u in t['inputs']}=={h for h in adj[v]if nodes[h][0]!=nodes[v][0]},v)
 study={(i,j)for j,t in page[0].items() for i in t}
 check(ends<=study,'impossible reach')
 segments=read('data/pairs.json')
 for name,pairs in [('direct',direct),('indirectOnly',ends-direct),('pageOnly',study-ends)]:
  check(set(map(tuple,segments[name]))==pairs and len(pairs)==path['pairs'][name],name)
 print('Graph',len(nodes),'incident declarations,',len(z['links']),'located direct links,',len(direct),'study arrows,',path['joins'],'named joins.')
 print('Study pairs with a forward route',len(study),'continuous',len(ends),'page only',len(study-ends))
 print('Longest witness',len(page[1])-1,'page steps versus',max(weight.values()),'changes on a continuous named trail.')

class Links(HTMLParser):
 def __init__(self):
  HTMLParser.__init__(self);self.found=[]
 def handle_starttag(self,t,attributes):
  self.found.extend(v for k,v in attributes if k in ('href','src') and v)

def verify_pages(d):
 import build
 from audit import gaps
 for f,body in build.generate().items():check(src(f)==body.encode(),f)
 for f,t in read('companions/manifest.json').items():check(digest('companions/'+f)==t['sha256'],f)
 count=0
 numerical_root=ROOT.parent/'examples/crab-apples'
 for doc in [*numerical_root.rglob('*.md'), *ROOT.rglob('*.md'),ROOT.parent/'examples/the-pitch-and-the-weld/README.md']:
  for link in re.findall(r'\]\(([^)]+)\)',doc.read_text(encoding='utf8')):
   u=urlsplit(link)
   if u.scheme or not u.path:continue
   dest=(doc.parent/unquote(u.path)).resolve()
   check(ROOT.parent in dest.parents and dest.exists(),(doc,link));count+=1
 for f in [*numerical_root.rglob('*.html'), ROOT/'directory.html',ROOT/'index.html',ROOT/'specimen-151/index.html',
           *(ROOT/c['experiment']['path'] for c in d['cards'] if c['interactive'])]:
  parser=Links()
  parser.feed(f.read_text(encoding='utf8'))
  for link in parser.found:
   u=urlsplit(link)
   if u.scheme or u.netloc or not u.path:continue
   dest=(f.parent/unquote(u.path)).resolve()
   check(ROOT.parent in dest.parents and dest.exists(),(f,link))
   count+=1
 print('PASS generated views, supporting sources and',count,'local links')
 results=gaps.compute()
 check(results==read('data/gaps.json'),'missing or altered handoff receipts')
 print('PASS hypothetical',len(results['hypothetical']['mixed']),'mixed,',len(results['hypothetical']['blocked']),'blocked. Observed',results['inspected']['totals'])

def main():
 d=read('catalog.json')
 import baskets
 joined=baskets.collect(d)
 check(set(range(1,279))<={c["id"] for c in d["cards"]}, "preserve original accessions")
 check(sum(len(k['rows']) for k in joined['kits'].values())==3954,'selected terms')
 check({int(k) for k,row in joined['routes'].items() if any(joined['experiments'][c['record']]['status']=='Differ' for c in row['checks'])}=={249,263}, 'keep the counterexamples')
 print("PASS paired source lines and stored comparisons",len(joined["kits"]),"kits,",len(joined["experiments"]),"unique numerical comparisons")
 page=validate(d)
 check(len(joined['experiments'])==309 and sum(len(c["checks"]) for c in joined["routes"].values())==348,"case coverage")
 check(all(s["checks"] for s in joined["routes"].values()),"missing numerical return")
 check(joined['kits']['thirty']['revision']==d['basketEdition']['numericalRevision'] and joined['kits']['thirty']['ids']==[36],"chord version")
 import subprocess
 subprocess.run([sys.executable,'-B',str(ROOT.parent/'examples/crab-apples/check.py'),'--records'],check=True)
 print('PASS',len(d['cards']),'accessions and',len(d['edges']),'relationships')
 evidence(d,page)
 verify_pages(d)
 print('The recorded graphs were checked. For a fresh Lean measurement see audit/README.md.')

if __name__=='__main__':main()
