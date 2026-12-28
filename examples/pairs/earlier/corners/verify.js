'use strict';
const A=require('node:assert/strict'),lib=require('./corners');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
let logs=0,gates=0,refused=0;
const seen=new Set();
for(const line of rows){
  const [type,n,a,b,y,no,m,...data]=line.split(' ').map(Number);
  if(type===1&&n===4){
    A.equal(lib.opening(m).price,data[0]);gates++;continue;
  }
  if(type!==2||n!==2||y||no)continue;
  const q={falseFailures:a,falsePasses:b,permissions:m};
  const book=lib.inspect(q);
  A.deepEqual([book.profiles,...lib.review(q,book).heights],data);
  seen.add(m);logs++;
}
A.equal(logs,243);A.equal(gates,15);
for(let m=0;m<=255;m++){
  if(seen.has(m))continue;
  A.throws(()=>lib.inspect({falseFailures:0,falsePasses:0,permissions:m}),/Keep/);
  refused++;
}
const q=require('./sample'),sample=lib.inspect(q);
A.equal(sample.price,2);
A.equal(lib.inspect({...q,permissions:255}).price,3);
A.throws(()=>lib.review(q,{...sample,price:3}),/Changed/);
A.throws(()=>lib.review({...q,permissions:255},sample),/Different/);
A.throws(()=>lib.inspect({...q,falsePasses:1.5}),/allowance/);
A.throws(()=>lib.opening(0),/one possible/);
sample.columns[0].plans[0][0]++;
A.throws(()=>lib.review(q,sample),/Changed/);
console.log('Node',process.version);
console.log('PASS',logs,'two-job prices and effect branches,',gates,'original log gates,',refused,'inadmissible masks, changed price and plan, stale answers and invalid counts');
