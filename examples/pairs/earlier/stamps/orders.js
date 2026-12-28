// Construct a concrete order and matching for every claimed total.
// Penalties and explanations retain their own order throughout.
(function(root){
"use strict";
function parse(source,partners,mode){
  const p=[],e=[];
  const groups=source.trim()?source.trim().toUpperCase().split(/\s+/):[];
  for(const [i,g]of groups.entries()){
    if(!/^[EP]+$/.test(g))throw Error('Use P and E only. Separate different times with spaces.');
    for(const x of g)(x==='P'?p:e).push(i);
  }
  if(p.length!==e.length||p.length>8)throw Error('Use equal counts of P and E, up to eight of each.');
  const link=partners.trim()?partners.trim().split(/\s+/).map(x=>/^\d+$/.test(x)?Number(x)-1:-1):null;
  if(link&&(link.length!==p.length||new Set(link).size!==p.length||
    link.some(x=>x<0||x>=p.length)))throw Error('Give each explanation number exactly once, starting at 1.');
  if(!['free','blocks','strict'].includes(mode))throw Error('Choose a time rule.');
  return {p,e,link,mode};
}
function word(r,n){
  let out='',shown=0;
  for(const end of r){out+='E'.repeat(end-shown)+'P';shown=end;}
  return out+'E'.repeat(n-shown);
}
function solve(q){
  const {p,e,mode,link}=q,n=p.length;
  const L=p.map(t=>e.filter(u=>u<t).length),U=p.map(t=>e.filter(u=>u<=t).length);
  const answers=new Map();
  function add(r,f){
    const k=f.reduce((s,a,i)=>s+Number(r[i]<=a),0);
    if(!answers.has(k))answers.set(k,{k,order:word(r,n),link:f.slice()});
  }
  if(link!==null){
    if(mode==='free'){
      for(let j=0;j<=n;j++)add(L.slice(0,j).concat(U.slice(j)),link);
    }else{
      const groups=[...new Set(p.filter((t,i)=>L[i]!==U[i]))];
      for(let mask=0;mask<(mode==='strict'?1:1<<groups.length);mask++){
        add(p.map((t,i)=>groups.includes(t)&&(mask>>groups.indexOf(t)&1)?L[i]:U[i]),link);
      }
    }
  }else{
    for(let k=0;k<=n;k++){
      const shift=p.map((_,i)=>i<k?n-k+i:i-k);
      if(mode==='strict'){add(U,shift);continue;}
      if(p.some((_,i)=>i+1>U[i]+k||L[i]+k>n+i))continue;
      if(mode==='free'){add(L.slice(0,k).concat(U.slice(k)),shift);continue;}
      const early=new Set(p.filter((_,i)=>U[i]+k>n+i));
      const r=p.map((t,i)=>early.has(t)?L[i]:U[i]);
      if(r.every((v,i)=>i+1<=v+k&&v+k<=n+i))add(r,shift);
    }
  }
  return {format:'timestamp-1',question:structuredClone(q),witnesses:[...answers.values()].sort((a,b)=>a.k-b.k)};
}
const api={parse,solve};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,prior]=process.argv.slice(2),read=p=>JSON.parse(require('node:fs').readFileSync(p,'utf8'));
    if(!file)throw Error('Use node orders.js sample.json [receipt.json]');
    const q=read(file),check=require('./verify-receipt');
    check.validate(q);
    const proof=prior?read(prior):solve(q);
    const result=check.review(q,proof);
    console.log(JSON.stringify(prior?result:proof,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Orders=api;
})(globalThis);
