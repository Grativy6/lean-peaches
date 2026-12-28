"use strict";
const A=require('node:assert/strict'),L=require('./labels'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
const code=(n,w)=>String(w).padStart(n,'0').split('').reverse().join('');
let count=0,examples=0,conditions=0;
for(const line of rows){
 const [type,n,r,w,d,,a,b,c,e]=line.split(' ').map(Number);
 if(type!==2)continue;
 const q={n,r,k:1,vote:code(n,w),review:code(n,d)},book=L.assess(q),ok=V.inspect(q,book);
 A.ok(ok.vote&&ok.seating);A.equal(a,ok.unused);
 A.equal(ok.targets.reduce((s,i)=>s+(1<<i),0),e);
 let reject=0,third=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const out=L.join(book,i,j);if(!out.length)reject++;else if(!out.includes(i)&&!out.includes(j))third++;
 }
 A.equal(reject,b);A.equal(third,c);count++;
}
for(let n=2;n<=12;n++)for(let r=2;r<=n;r++)for(let k=1;k<r;k++){
 const q=L.example(n,r,k),book=L.assess(q),ok=V.inspect(q,book);
 A.ok(ok.vote&&ok.seating);A.deepEqual([new Set(q.vote).size,new Set(q.review).size],book.minimum);
 const h=n+1-r;
 if(h>=2&&2*h<=n)A.ok(ok.targets.length>=n-2);examples++;
 for(const bad of [{...q,vote:'0'.repeat(n)},{...q,review:'0'.repeat(n)}]){
  V.inspect(bad,L.assess(bad));conditions++;
 }
}
const q=require('./sample'),book=L.assess(q);A.deepEqual(L.join(book,0,3),[1]);
const wrong={...q,vote:q.review,review:q.vote},no=L.assess(wrong);
A.ok(no.conflict&&no.cross);V.inspect(wrong,no);
no.conflict.board='----';A.throws(()=>V.inspect(wrong,no),/shared board/);
A.throws(()=>V.inspect(q,{...book,unused:1}),/unused/);
A.throws(()=>V.inspect(wrong,book),/Different/);
book.table[1].splice=[1,3];A.throws(()=>V.inspect(q,book),/source names/);
A.throws(()=>L.assess({...q,vote:'00'}),/letters/);A.throws(()=>L.assess({...q,k:3}),/names/);
A.equal(count,1950);
console.log('Node',process.version);
console.log('PASS',count,'pairs of minimum codes,',examples,'constructed schemes,',conditions,'constant-code trials. Rejected changed conflict board, spliced witness, empty-cell count, stale question and invalid inputs.');
