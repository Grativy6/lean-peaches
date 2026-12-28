"use strict";
const F=require('./floors'),R=require('./review'),A=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const sample=require('./sample.json');
function check(q){
  const {receipt,views}=F.produce(q),r=R.review(q,receipt);
  return {...r,largest:views[0].by.size};
}
const prior=F.produce(sample).receipt;
const top=R.review(sample,prior);
A.equal(top.price,8);A.equal(check({...sample,posted:true}).price,4);
for(const posted of [false,true]){
  const q={n:3,times:[1,5],posted,loss:1};
  const a=check(q);A.equal(a.price,posted?2:3);A.equal(a.largest,2);
  const b=check({...q,times:[1,5,7]});A.equal(b.price,2);
  A.equal(b.residue,posted?2:3);
  A.equal(check({...q,times:[]}).price,3);
  A.equal(check({...q,times:[1,1,5,5]}).price,1);
}
console.log('PASS 4/8 labels, triangle, wrong parity beyond two sweeps, repeated and empty times');
const counts=[0,0,0];
for(const line of fs.readFileSync(path.join(__dirname,'results/rows.txt'),'utf8').trim().split('\n')){
  const [kind,n,a,b,c,x,y,z]=line.split(' ').map(Number);
  const maskTimes=count=>Array.from({length:count},(_,i)=>i).filter(t=>a>>t&1);
  if(kind===3&&n<=8){
    A.equal(check({n,times:maskTimes(n),loss:b,posted:true}).price,x);counts[0]++;
  }
  if(kind===4&&n<=12&&n/a*b<=16){
    const times=Array.from({length:n/a*b},(_,i)=>a*i);
    A.equal(check({n,times,loss:c,posted:true}).price,x);
    A.equal(check({n,times,loss:c,posted:false}).price,y);
    counts[1]++;
  }
  if(kind===5){
    const v=check({n,times:maskTimes(2*n),loss:b,posted:false});
    const edges=v.edges.reduce((bits,row,i)=>bits|((row&((1<<i)-1))<<(i*n)),0);
    A.deepEqual([edges,v.price,v.residue],[x,y,z]);counts[2]++;
  }
}
console.log('PASS schedule rows, repeated sweeps and hidden-clock cases against numerical table',...counts);
for(const change of [
  p=>p.format='other',p=>p.question.times[0]=1,p=>p.question.posted=true,
  p=>p.question.loss=2,p=>p.labels.fill(0),p=>p.labels[0]=8,p=>p.labels.pop(),
  p=>p.proofs.pop(),p=>p.proofs.push(p.proofs[0]),p=>p.proofs[0].word=[999],
  p=>p.proofs[0].right=[],p=>p.proofs[0].left.fill(1)
]){
  const q=structuredClone(prior);change(q);
  A.throws(()=>R.review(sample,q));
}
for(const bad of [{n:0},{n:13},{times:[2,1]},{loss:3},{times:[1.2]},{posted:1},{times:Array(17).fill(1)}])
  A.throws(()=>F.produce({...sample,...bad}));
console.log('REJECT 12 changed records plus malformed questions');
