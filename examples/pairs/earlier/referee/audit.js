// Recover the possible truths from actual ways of filling the blanks.
// A conflict on one visible vote total proves that two labels must differ.
(function(root){
"use strict";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function need(p,msg){if(!p)throw Error(msg)}
function inspect(q,receipt){
  const {note,...book}=receipt;
  need(book.format==='referee-1'&&eq(book.question,q),'Different inputs or promise.');
  need(note===undefined||typeof note==='string','A note must be text.');
  need(eq(Object.keys(book).sort(),'blind clique format informed question rows'.split(' ')),'Wrong receipt fields.');
  const {n,w,k,s,m,exact}=q,v=n-w;
  const rows=new Map(),labels=new Set();
  const sizes=Array.from({length:v+1},()=>new Set());
  for(let r=0;r<=w&&r<=k;r++){
    const cells=Array(v+1).fill(0);
    let found=false;
    for(let delay=0;delay<=s&&delay+r<=w;delay++){
      const covers=w-r-delay;
      if(covers>m)continue;
      found=true;
      for(let coveredYes=0;coveredYes<=covers;coveredYes++)for(let y=0;y<=v;y++){
        if(y+coveredYes+r<=k)cells[y]|=1;
        if(v-y+covers-coveredYes+r<=k)cells[y]|=2;
      }
    }
    if(!found)continue;
    const item=book.rows[rows.size];
    need(item?.refusals===r&&item.budget===Math.min(v,k-r)&&eq(item.mask,cells),'Altered refusal row or truth set.');
    need(Number.isInteger(item.label)&&item.label>=0&&item.label<book.blind,'Label out of bounds.');
    labels.add(item.label);rows.set(r,item);
    for(let i=0;i<cells.length;i++)if(exact||cells[i])sizes[i].add(cells[i]);
  }
  need(book.rows.length===rows.size&&labels.size===book.blind,'Row or alphabet count differs.');
  need(Math.max(...sizes.map(g=>g.size))===book.informed,'Wrong informed price.');
  const pair=(a,b)=>a.mask.some((x,i)=>x!==b.mask[i]&&(exact||x*b.mask[i]!==0));
  for(const a of rows.values())for(const b of rows.values())
    need(a.label!==b.label||!pair(a,b),'One label gives incompatible answers.');
  const c=book.clique;
  need(Array.isArray(c)&&c.length===book.blind&&new Set(c).size===c.length&&c.every(i=>rows.has(i)),'Missing lower bound.');
  for(const i of c)for(const j of c)if(i!==j)
    need(pair(rows.get(i),rows.get(j)),'The claimed witnesses can share a message.');
  return {blind:book.blind,informed:book.informed,labels:[...labels].sort((a,b)=>a-b)};
}
if(typeof module!=='undefined')module.exports={inspect};else root.RefAudit={inspect};
})(globalThis);
