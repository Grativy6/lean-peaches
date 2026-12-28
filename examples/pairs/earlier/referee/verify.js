"use strict";
const A=require('node:assert/strict'),P=require('./referee'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
let cases=0,pairs=0;
for(const line of rows){
  const [type,n,w,k,s,m,r,t,c,d,e,f,g]=line.split(' ').map(Number);
  if(!type)continue;
  for(const exact of [false,true]){
    const q={n,w,k,s,m,exact},b=P.table(q);
    if(type===1){
      const check=V.inspect(q,b);
      A.equal(b.rows.length,c);A.equal(check.blind,exact?e:d);A.equal(check.informed,exact?g:f);cases++;
    }else{
      const example=P.comparison(b,r,t),word=exact?d:c;
      if(!word)A.equal(example,null);
      else A.equal(example.yes,Math.log2(word&-word));
      pairs++;
    }
  }
}
const q=require('./sample'),book=P.table(q);
A.deepEqual(summary(book),[3,2]);A.equal(cases,14964);A.equal(pairs,88344);
function summary(data){return [data.blind,data.informed]}
A.throws(()=>V.inspect({...q,exact:true},book),/Different/);
A.throws(()=>V.inspect(q,{...book,clique:[0,1,1]}),/lower bound/);
A.throws(()=>V.inspect(q,{...book,informed:1}),/informed/);
A.throws(()=>P.table({...q,w:6}),/seats/);
book.rows[2].label=book.rows[0].label;A.throws(()=>V.inspect(q,book),/count|incompatible/);
book.rows[1].mask[0]=0;A.throws(()=>V.inspect(q,book),/truth set/);
const full=P.table({n:8,w:4,k:3,s:1,m:3,exact:true}),live=P.table({...full.question,exact:false});
A.deepEqual(summary(full),[4,3]);A.deepEqual(summary(live),[2,2]);
A.equal(P.comparison(live,1,2),null);A.equal(P.comparison(full,1,2).yes,2);
console.log('Node',process.version);
console.log('PASS',cases,'price tables and',pairs,'pair checks. Rejected stale promise, missing lower bound, altered price, label, cell and overfull board.');
