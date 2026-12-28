"use strict";
const A=require('node:assert/strict'),P=require('./papers'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
const bits=m=>Array.from({length:15},(_,i)=>i).filter(i=>m>>i&1);
const fresh=(n,k,q,cuts)=>({signs:[n-1,n-1,n-1,n-1],k,q,cuts});
let rings=0,targets=0,limits=0;
for(const line of rows){
  const [type,n,k,m,v,a,b,c,d]=line.split(' ').map(Number);
  if(type===0){
    const signs=Array.from({length:n},(_,i)=>(k>>(2*i))&3);
    const ledgers=P.books(signs);
    A.equal(ledgers.length,a);
    if(a){
      const ts=ledgers.map(t=>t[0]);
      A.deepEqual(ts,V.span(signs));A.equal(ts[0],b);A.equal(ts.at(-1),c);
    }else A.throws(()=>V.span(signs));
    rings++;
  }
  if(type===1){
    const q=fresh(n,k,2,bits(m)),book=P.plan(q);
    A.equal(V.review(q,book).price,a);
    A.equal(book.classes.length,b);A.equal(Math.min(...book.classes.map(([x,y])=>y-x+1)),c);
    A.deepEqual(book.classes.filter(([x,y])=>x===y).map(r=>r[0]),bits(d));
    targets++;
  }
  if(type===2){
    const q=fresh(n,k,m,P.maximum(n,k,m)),book=P.plan(q);
    A.equal(V.review(q,book).withinBudget,true);
    A.equal(book.classes.length,a);limits++;
  }
}
A.deepEqual([rings,targets,limits],[21844,21886,1225]);
const q=require('./sample'),bad=fresh(5,2,2,[1]),base=P.plan(q);
A.equal(V.review(bad,P.plan(bad)).reachable,false);
A.throws(()=>V.review(q,{...base,price:2}),/paper count/);
A.throws(()=>V.review(q,{...base,window:[3,4,4]}),/crowded/);
A.throws(()=>V.review(q,{...base,assignment:[[3],[4],[4]]}),/produce/);
A.throws(()=>V.review(q,{...base,maxCuts:[3,4,5,7]}),/maximum/);
A.throws(()=>V.review({...q,q:3},base),/Different/);
A.throws(()=>P.plan({...q,cuts:[3,3]}),/increasing/);
A.throws(()=>P.plan({...q,signs:[1,1,1]}),/No ledger/);
A.deepEqual(P.story().map(r=>[r.left,r.right]),[[0,1],[0,1],[0,0],[1,0],[1,0]]);
console.log('Node',process.version);
console.log('PASS',rings,'boards,',targets,'exact requests,',limits,'maxima. Rejected short margin, changed prices, cuts, witness, maximum, stale inputs, duplicate cut and inconsistent board.');
