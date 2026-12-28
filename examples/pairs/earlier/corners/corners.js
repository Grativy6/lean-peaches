// Two fresh jobs. Keep all workers and both effects for the fully able one.
(function(root){
"use strict";
const requireThat=(test,message)=>{if(!test)throw Error(message)};
function canonical(q){
  const {falseFailures:a,falsePasses:b,permissions:m}=q;
  requireThat([a,b].every(i=>Number.isInteger(i)&&i>=0&&i<=2),'Each error allowance must be 0, 1 or 2.');
  requireThat(Number.isInteger(m)&&m>=192&&m<=255,'Keep both effects for the worker who meets both standards.');
  for(let w=0;w<3;w++)
    requireThat(m&(3<<(2*w)),'Keep at least one effect for every worker.');
  return {falseFailures:a,falsePasses:b,permissions:m};
}
function inspect(q){
  const question=canonical(q),{falseFailures:a,falsePasses:b,permissions:m}=question;
  let profiles=12;
  const columns=[];
  for(let e=0;e<2;e++){
    const rivals=[0,1,2].filter(w=>m&(1<<(2*w+e)));
    if(rivals.length)profiles|=1<<e;
    let best=Infinity,plans=[];
    for(let cut=0;cut<=b+1;cut++)for(let weld=0;weld<=b+1;weld++){
      if(!rivals.every(w=>((w&1)?0:cut)+((w&2)?0:weld)>b))continue;
      if(cut+weld<best){best=cut+weld;plans=[]}
      if(cut+weld===best)plans.push([cut,weld]);
    }
    columns.push({effect:e,rivals,plans,count:best?a+best:0});
  }
  return {format:'corners-1',question,profiles,columns,price:1+Math.max(...columns.map(c=>c.count))};
}
// Tiny second route. Store the work log rather than a required pass count.
function tree(raw){
  const {falseFailures:a,falsePasses:b,permissions:m}=canonical(raw);
  const memo=new Map();
  function solve(p0,p1,n0,n1,heard){
    const k=[p0,p1,n0,n1,heard].join('/');
    if(memo.has(k))return memo.get(k);
    let mask=0;
    for(let w=0;w<4;w++){
      if(((w&1)?n0:0)+((w&2)?n1:0)>a||((w&1)?0:p0)+((w&2)?0:p1)>b)continue;
      mask|=(((m>>(2*w))&3)&heard)<<(w===3?2:0);
    }
    if(!(mask&(mask-1)))return 0;
    let best=Infinity;
    // A further identical result beyond either cap cannot eliminate another
    // worker, so a repeated saturated query cannot be an optimal opener.
    if(p0<=b&&n0<=a)best=Math.min(best,1+Math.max(solve(p0+1,p1,n0,n1,heard),solve(p0,p1,n0+1,n1,heard)));
    if(p1<=b&&n1<=a)best=Math.min(best,1+Math.max(solve(p0,p1+1,n0,n1,heard),solve(p0,p1,n0,n1+1,heard)));
    if(heard===3)best=Math.min(best,1+Math.max(solve(p0,p1,n0,n1,1),solve(p0,p1,n0,n1,2)));
    requireThat(Number.isFinite(best),'Open terminal state');
    memo.set(k,best);return best;
  }
  return [1,2,3].map(e=>solve(0,0,0,0,e));
}
function review(q,receipt){
  const now=inspect(q),{note,...data}=receipt;
  if(note!==undefined)requireThat(typeof note==='string','Notes must be plain text.');
  requireThat(JSON.stringify(canonical(data.question))===JSON.stringify(now.question),'Different experiment. Make a fresh receipt.');
  requireThat(JSON.stringify(now)===JSON.stringify(data),'Changed receipt. Check the permissions, plans and prices.');
  const heights=tree(q);
  requireThat([...now.columns.map(c=>c.count),now.price].every((x,i)=>x===heights[i]),'Tree and cover disagree.');
  return {heights,price:now.price};
}
function opening(g){
  requireThat(Number.isInteger(g)&&g>0&&g<=15,'Leave at least one possible pair.');
  const work=!!((g&3)&&(g&12)),effect=!!((g&5)&&(g&10));
  const count=[1,2,4,8].filter(b=>g&b).length;
  return {work,effect,count,price:count>2?2:count-1};
}
const api={canonical,inspect,tree,review,opening};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=p=>JSON.parse(require('node:fs').readFileSync(p,'utf8'));
    if(!file)throw Error('Use node corners.js sample.json [receipt.json]');
    const data=read(file),q=data.question||data;
    const receipt=old?read(old):data.question?data:inspect(q);
    const result=review(q,receipt);
    console.log(JSON.stringify(old||data.question?result:receipt,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Corners=api;
})(globalThis);
