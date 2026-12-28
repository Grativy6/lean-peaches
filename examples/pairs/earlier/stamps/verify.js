"use strict";
const A=require('node:assert/strict'),path=require('node:path'),fs=require('node:fs');
const W=require('./orders'),V=require('./verify-receipt');
const raw=fs.readFileSync(path.join(__dirname,'results/rows.txt'),'utf8').trim().split('\n');
const digits=(n,x)=>Array.from({length:n},(_,i)=>Math.floor(x/(11**i))%11);
const budget=[0,0,0];
const hist=new Map();
function check(q){
  const cert=W.solve(q),review=V.review(q,cert);
  return review.mask;
}
function allLinks(n,fn,link=[]){
  if(link.length===n){fn(link);return}
  for(let i=0;i<n;i++)if(!link.includes(i))allLinks(n,fn,link.concat(i));
}
for(const row of raw){
  const [kind,n,p,e,mask,count]=row.split(' ').map(Number);
  if(kind===2&&n<=4)hist.set([n,p,e,mask].join('/'),count);
}
for(const row of raw){
  const [kind,n,P,E,,size,free,blocks]=row.split(' ').map(Number);
  if(kind!==1)continue;
  const p=digits(n,P),e=digits(n,E),q={p,e,link:null,mode:'free'};
  A.equal(check(q),free);A.equal(check({...q,mode:'blocks'}),blocks);
  check({...q,mode:'strict'});
  budget[0]++;if(free!==blocks)budget[1]++;
  if(n<=4){
    allLinks(n,link=>{
      const mask=check({...q,link});
      const key=[n,P,E,mask].join('/');
      A.ok(hist.get(key)>0);hist.set(key,hist.get(key)-1);
      check({...q,link,mode:'blocks'});check({...q,link,mode:'strict'});
      budget[2]++;
    });
  }
}
A.ok([...hist.values()].every(n=>n===0));
A.deepEqual(budget,[29778,128,63200]);
console.log('PASS',budget[0],'clock patterns,',budget[1],'with gaps and',budget[2],'fixed-link cases');
const sample=require('./sample.json'),p=W.solve(sample);
A.equal(V.review(sample,p).mask,7);
A.equal(check({...sample,mode:'blocks'}),5);
A.equal(check({...sample,mode:'strict'}),1);
A.equal(check(W.parse('E PPPEEE P','','free')),15);
A.equal(check(W.parse('E PPPEEE P','','blocks')),13);
for(const tweak of [
  z=>z.witnesses.splice(1,1),z=>z.witnesses[1].link.fill(0),
  z=>z.witnesses[1].order='PPPP',z=>z.witnesses[1].k=0,
  z=>z.witnesses[1].order='EEPP',z=>z.format='undefined',
  z=>z.question.mode='blocks',z=>z.question.link=[0,1],z=>z.question.p[1]=1
]){
   const bad=structuredClone(p);tweak(bad);A.throws(()=>V.review(sample,bad));
}
const manual=structuredClone(p);manual.question.mode='blocks';
A.throws(()=>V.review(manual.question,manual),/split/);
const a=W.parse('PP EE','','free'),b=W.solve(a);b.witnesses[0].order='EEPP';
A.throws(()=>V.review(a,b),/time/);
console.log('REJECT 11 corruptions including a missing interior, changed policy, split block and moved timestamp');
for(const input of ['F','E PPP','PE'.repeat(9)])A.throws(()=>W.parse(input,'','free'));
for(const input of ['1','1 0','2 2','1 +2'])A.throws(()=>W.parse('PPEE',input,'free'));
for(const n of [0,8]){
  const src='PE'.repeat(n);
  A.equal(check(W.parse(src,'','free')),(1<<(n+1))-1);
  A.equal(check(W.parse(src,'','blocks')),1|(1<<n));
  A.equal(check(W.parse(src,'','strict')),1);
}
console.log('PASS bad inputs, empty and eight-case boundaries');
