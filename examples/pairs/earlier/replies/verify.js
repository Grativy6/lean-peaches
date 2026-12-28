"use strict";
const A=require('node:assert/strict'),path=require('node:path'),fs=require('node:fs');
const W=require('./replies'),V=require('./audit'),q=require('./sample.json');
function options(q){
  const book=W.search(q),h=V.review(book.question,book);
  return [h.total,h.outcomes.map(x=>x.change)];
}
A.deepEqual(options(q),[6,[-1,0,1]]);
A.deepEqual(options({...q,stock:[0,0,1,3,3,4,4]}),[2,[-1,1]]);
A.deepEqual(options({...q,stock:[0,0,1,3,4,4]}),[1,[-1]]);
A.deepEqual(options({...q,stock:[0,0,3,3,4,4]}),[1,[1]]);
A.deepEqual(options({...q,oldBest:45}),[0,[]]);
const summary=new Map();
let checked=0,overlap=0;
for(const line of fs.readFileSync(path.join(__dirname,'results/rows.txt'),'utf8').trim().split('\n')){
  const [kind,code,i,j,reverse,...fields]=line.split(' ').map(Number);
  if(kind!==1&&kind!==2)continue;
  const n=kind===1?6:3,base=kind===1?7:9,cost=(base-1)/2;
  const values=Array.from({length:n},(_,t)=>Math.floor(code/base**t)%base);
  const {beforeScores:a,afterScores:b,old,now}=W.trace(values,cost,reverse?[j,i]:[i,j]);
  const mask=xs=>xs.reduce((s,t)=>s|1<<t,0);
  const X=Math.max(...a),Y=Math.max(...b),drop=a[i]-b[i],rise=b[j]-a[j];
  A.deepEqual([mask(old),mask(now),X,Y,drop,rise,Y-X],fields);
  if(kind===1)checked++;else overlap++;
  if(kind!==1||mask(old)!==(1<<i)||mask(now)!==(1<<j))continue;
  const key=JSON.stringify(W.canonical({stock:values,oldStop:i,newStop:j,cost,oldBest:X,drop,rise}));
  if(!summary.has(key))summary.set(key,new Map());
  const data=summary.get(key);data.set(Y-X,(data.get(Y-X)||0)+1);
}
for(const [key,expected]of summary){
  const data=JSON.parse(key);
  A.deepEqual(V.counts(data),expected);
  const book=W.search(data);V.review(data,book);
  A.deepEqual(new Map(book.answers.map(r=>[r.change,r.count])),expected);
}
console.log('PASS',checked,'separated and',overlap,'overlap profiles,',summary.size,'distinct strict logs with their full inventory counts');
let sets=0,shown=0;
for(let c=1;c<=6;c++)for(let mask=1;mask<2**(2*c-1);mask++){
  const values=Array.from({length:2*c-1},(_,i)=>i).filter(i=>mask>>i&1).map(i=>i-c+1);
  const expected=[2*c,2*c,0,0,2*c,...values.flatMap(v=>[0,c+v])].sort((a,b)=>a-b);
  for(const w of values){
    const r=W.menu(c,values,w);
    A.deepEqual(r.before.slice().sort((a,b)=>a-b),expected);
    A.deepEqual(r.beforeScores.map((x,i)=>r.afterScores[i]-x),r.beforeScores.map((_,i)=>i===2?-2*c:i===5?2*c:0));
    shown++;
  }
  sets++;
}
console.log('PASS',sets,'nonempty outcome sets and',shown,'actual constructions through cost six');
const ref=W.search(q);
for(const damage of [
  p=>p.answers.pop(),p=>p.answers[0].count++,p=>p.question.drop--,
  p=>p.question.stock[0]=11,p=>p.answers[0].order.reverse(),
  p=>p.answers[0].order[1]=42,p=>p.answers[0].change=0,
  p=>p.format='other',p=>p.answers.splice(1,1)
]){
  const v=structuredClone(ref);damage(v);A.throws(()=>V.review(q,v));
}
for(const patch of [{cost:0},{drop:1},{newStop:3},{stock:[]},{stock:Array(9).fill(1)}])
  A.throws(()=>W.search({...q,...patch}));
const bad=W.trace([6,1,7],4,[1]);A.deepEqual(bad.old,[1,3]);A.deepEqual(bad.now,[3]);
const both=W.trace([6,0,3],4,[2,1]);A.deepEqual(both.old,[1]);A.deepEqual(both.now,[2]);
console.log('PASS the hole, tie and reversed-overlap controls. REJECT nine altered receipts.');
