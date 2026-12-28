// Literal ledgers. A candidate is specified by a sign and the corrected numeral.
(function(root){
"use strict";
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const range=n=>Array.from({length:n},(_,i)=>i);
function canonical(data){
  const {n,low,high}=data;
  if(!Number.isInteger(n)||n<1||n>13||n%2!==1)throw Error('Choose an odd ring size from 1 to 13.');
  for(const points of [low,high])
    if(!Array.isArray(points)||!points.every((j,i)=>Number.isInteger(j)&&j>=0&&j<n&&(!i||points[i-1]<j)))
      throw Error('List distinct, increasing sign positions on this ring.');
  if(!low.length&&!high.length)throw Error('No ledger fits. Keep at least one possible location for one of the two repairs.');
  return {n,low:[...low],high:[...high]};
}
function worlds(q){
  const rows=[];
  for(const amount of [0,2])for(const sign of amount?q.high:q.low){
    const sales=Array(q.n);
    sales[sign]=amount/2;
    for(let d=1;d<q.n;d++){
      const here=(q.n+sign-d)%q.n;
      sales[here]=1-sales[(here+1)%q.n];
    }
    rows.push({sign,amount,sales});
  }
  return rows;
}
function search(n,rows,all){
  if(!rows.length)return null;
  const cache=new Map(),goal=w=>all?w.sign+'/'+w.amount:w.amount;
  const positions=range(n);
  function play(group){
    const key=group.map(w=>n*w.amount+w.sign).join('.');
    if(cache.has(key))return cache.get(key);
    if(group.every(w=>goal(w)===goal(group[0])))return {depth:0,answer:goal(group[0])};
    let best;
    for(const i of positions){
      const left=group.filter(w=>w.sales[i]===0),right=group.filter(w=>w.sales[i]===1);
      if(!left.length||!right.length)continue;
      const zero=play(left),one=play(right),depth=1+Math.max(zero.depth,one.depth);
      if(!best||depth<best.depth)best={depth,book:i,zero,one};
    }
    if(!best)throw Error('Unseparated ledgers.');
    cache.set(key,best);
    return best;
  }
  const tests=new Set();
  for(const x of rows)for(const y of rows)if(goal(x)!==goal(y))
    tests.add(positions.reduce((m,i)=>x.sales[i]===y.sales[i]?m:m|1<<i,0));
  const clauses=[...tests].sort((a,b)=>a-b);
  let opt=(1<<n)-1,cost=n;
  for(let m=0;m<(1<<n);m++){
    let d=0;for(let j=m;j;j&=j-1)d++;
    if(d<cost&&clauses.every(t=>t&m)){cost=d;opt=m}
  }
  return {fixed:positions.filter(i=>opt>>i&1),tree:play(rows)};
}
function solve(raw){
  const question=canonical(raw),{n,low,high}=question,rows=worlds(question);
  const both=same(low,high),xs=[...new Set([...low,...high])].sort((a,b)=>a-b);
  const gaps=xs.map((j,i)=>(xs[i+1]??xs[0]+n)-j);
  const open=g=>g.length>0&&range(n).every(i=>g.some(w=>w.sales[i]!==g[0].sales[i]));
  const a=rows.filter(w=>w.amount===0),b=rows.filter(w=>w.amount===2);
  return {format:'bell-1',question,both,gaps,privacy:[open(a),open(b)],amount:search(n,rows,false),
    ledger:search(n,rows,true),zero:search(n,a,true),two:search(n,b,true)};
}
const api={canonical,range,worlds,solve};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node bell.js sample.json [receipt.json]');
    const data=read(file),q=canonical(data.question||data),book=old?read(old):data.question?data:solve(q);
    const result=require('./audit').inspect(q,book);
    console.log(JSON.stringify(old||data.question?result:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Books=api;
})(globalThis);
