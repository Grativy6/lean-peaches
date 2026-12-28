"use strict";
const A=require('node:assert/strict'),B=require('./bell'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
const points=(n,m)=>B.range(n).filter(i=>m>>i&1);
let shared=0,other=0;
for(const line of rows){
  const [t,n,m,h,...data]=line.split(' ').map(Number);
  if(t===1)continue;
  const q={n,low:points(n,m),high:points(n,t?h:m)},book=B.solve(q),check=V.inspect(q,book);
  if(t===0){
    shared++;
    A.deepEqual([Number(book.privacy[0]),...check.amount,...check.ledger,...check.zero],data);
    A.deepEqual(check.zero,check.two);
  }else{other++;A.deepEqual(check.amount,data)}
}
A.equal(other,17472);A.equal(shared,2724);
for(const q of [{n:13,low:B.range(13),high:B.range(13)},{n:13,low:[0,4,10,11],high:[1,5,9,10,11]}])V.inspect(q,B.solve(q));
const q=require('./sample'),book=B.solve(q);
A.throws(()=>V.inspect({...q,low:[1]},book),/Different/);
A.throws(()=>B.solve({...q,low:[1,1]}),/increasing/);
A.throws(()=>B.solve({n:4,low:[0],high:[]}),/odd/);
A.throws(()=>B.solve({n:5,low:[],high:[]}),/No ledger/);
book.amount.fixed=[];A.throws(()=>V.inspect(q,book),/Fixed plan/);
const wrong=B.solve(q);let leaf=wrong.amount.tree;while(leaf.depth)leaf=leaf.zero;
leaf.answer=2-leaf.answer;A.throws(()=>V.inspect(q,wrong),/leaf/);
const stale=B.solve(q);stale.gaps[0]++;A.throws(()=>V.inspect(q,stale),/gap/);
console.log('Node',process.version);
console.log('PASS',shared,'shared cases,',other,'complete-state families, two size-13 controls. Rejected altered fixed panel, leaf, gaps, stale scope and invalid inputs.');
