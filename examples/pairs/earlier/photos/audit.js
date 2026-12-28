// Derive whole ledgers from the bad edge itself and reconstruct the reports from missing visits.
(function(root){
"use strict";
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
function need(g,msg){if(!g)throw Error(msg)}
function ledger(m,s,j){
  const x=Array(m+1);
  x[j]=x[j+1]=s;
  for(let i=j;i>0;i--)x[i-1]=1-x[i];
  for(let i=j+2;i<=m;i++)x[i]=1-x[i-1];
  return x;
}
function inspect(q,receipt){
  const {note,...book}=receipt;
  need(note===undefined||typeof note==='string','The note must be text.');
  need(book.format==='more-clues-1'&&eq(q,book.question),'Different photos, correction or promise.');
  need(eq(Object.keys(book).sort(),'a all fixed format minimum omissions question universal'.split(' ')),'Unexpected receipt fields.');
  const {m,h,s,photos}=q,d=photos.length;
  const signs=Array.from({length:m},(_,j)=>j),ledgers=signs.map(j=>ledger(m,s,j));
  const all=[],extra=photos.map(()=>[]);
  for(const j of signs){
    const missing=[];
    photos.forEach((p,i)=>{if(!p.includes(j))missing.push(i)});
    if(!missing.length)all.push(j);else if(missing.length===1)extra[missing[0]].push(j);
  }
  const a=all.length===1?all[0]:null;
  need(eq(all,book.all)&&a===book.a,'Changed joint locations.');
  need(book.omissions.length===d,'Missing an omission.');
  let fixed=a!==null,universal=fixed;
  for(let i=0;i<d;i++){
    const v=book.omissions[i],live=all.concat(extra[i]).sort((x,y)=>x-y);
    need(eq(live,v.positions)&&v.rows.length===m+1,'Different surviving locations.');
    let one=m+1,both=m+1;
    for(let u=0;u<=m;u++){
      const t=[[],[]];
      for(const z of live)t[ledgers[z][u]].push(z);
      need(eq(v.rows[u].zero,t[0])&&eq(v.rows[u].one,t[1]),'Wrong witness locations at stall '+u+'.');
      both=Math.min(both,t[0].length,t[1].length);
      if(a!==null)one=Math.min(one,t[1-ledgers[a][u]].length);
    }
    need(v.any===both&&v.actual===(a===null?null:one),'Altered margins.');
    fixed=fixed&&one>=h;universal=universal&&both>=h;
  }
  need(fixed===book.fixed&&universal===book.universal,'Wrong guarantee.');
  const size=1+photos.reduce(t=>t+h+h,0);
  need(eq(book.minimum,{signs:size,hidden:size-2*h}),'Wrong minimum.');
  if(fixed){
    need(m>=size&&photos.every(p=>p.length>=size-2*h),'The reported plan is too small.');
    if(m===size){
      need(universal,'Minimum-size layout separates the promises.');
      for(const row of extra){
        need(row.length===2*h,'An omission has the wrong number of rivals.');
        for(let i=1;i<m;i+=2)need(row.includes((a+i)%m)===row.includes((a+i+1)%m),'Split neighboring pair.');
      }
    }
  }
  return {surviving:all,fixed,universal};
}
if(typeof module!=='undefined')module.exports={inspect,ledger};else root.PhotoAudit={inspect,ledger};
})(globalThis);
