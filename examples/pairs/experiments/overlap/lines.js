(function(root){
"use strict";
const J=typeof module!=='undefined'?require('./judge.js'):root.LineJudge;
function graph(net){
  const {word,rows,n}=net,p=[0],adj=Array.from({length:n+1},()=>[]);
  for(let i=0;i<n;i++){
    const swap=Number(word[i]);
    p.push(p[i]+swap);
    adj[i+1-swap].push([i+swap,0]);
  }
  rows.forEach(([i,j,l,u],x)=>{
    const k=p[j]-p[i];
    if(k===l)adj[j].push([i,x+1]);
    if(k===u)adj[i].push([j,x+1]);
  });
  return {n,p,adj};
}
function walk(g,mask,up){
  const {n,p,adj}=g,start=up?0:n,end=n-start,prev=[],q=[start];
  prev[start]=[-1,0];
  for(const i of q){
    if(i===end)break;
    for(const [j,id]of adj[i])if(!prev[j]&&(!id||mask>>(id-1)&1)){
      prev[j]=[i,id];q.push(j);
    }
  }
  if(prev[end]){
    const steps=[];
    for(let i=end;i!==start;i=prev[i][0])steps.push([i,prev[i][1]]);
    return {steps:steps.reverse()};
  }
  const h=p.map((s,i)=>s+Number(!prev[i]));
  return {rival:h.slice(1).map((x,i)=>x-h[i]).join('')};
}
function tryMask(net,mask,g=graph(net)){
  const trials={};
  for(const name of ['lower','upper']){
    const up=name==='upper',x=walk(g,mask,up);
    if(x.steps)J.path(net,mask,x.steps,up);
    else{
      const r=J.inspect(net,x.rival);
      if(r.miss&mask||r.value!==net.target+(up?1:-1))throw Error('Bad rival.');
    }
    trials[name]=x;
  }
  return trials;
}
function cover(net,job,best,examples){
  // Try to give the short packing proof first. Overlap is allowed in the fallback.
  const k=J.size(best);
  if(!k)return [];
  const rivals=[...examples].sort((a,b)=>J.size(a[0])-J.size(b[0])||a[0]-b[0]);
  let union=0,words=[];
  for(const [bad,w]of rivals)if(!(union&bad)){
    union|=bad;words.push(w);if(words.length===k)return words;
  }
  words=[];
  const masks=[];
  for(let i=0;i<1<<net.rows.length;i++)if(J.size(i)===k-1)masks.push(i);
  for(const [bad,word]of rivals)if(masks.some(s=>!(s&bad))){
    words.push(word);
    for(let i=masks.length-1;i>=0;i--)if(!(masks[i]&bad))masks.splice(i,1);
    if(!masks.length)return words;
  }
  throw Error('Incomplete '+job+' proof.');
}
function make(raw){
  const net=J.read(raw),g=graph(net);
  const result={format:'shared-lines-1',word:net.word,rows:net.rows};
  const subsets=Array.from({length:1<<net.rows.length},(_,i)=>i).sort((a,b)=>J.size(a)-J.size(b)||a-b);
  const inventories=Object.fromEntries(J.jobs.map(job=>[job,new Map()]));
  for(const s of subsets){
    const x=tryMask(net,s,g);
    for(const job of J.jobs)if(!result[job]){
      const jobs=job==='joint'?['lower','upper']:[job];
      const wrong=jobs.map(k=>x[k].rival).filter(Boolean);
      if(!wrong.length){
        const ticket={mask:s,words:cover(net,job,s,inventories[job])};
        for(const k of jobs)ticket[k]=x[k].steps;
        result[job]=ticket;
      }else if(s===subsets.length-1)result[job]={mask:null,rival:wrong[0]};
      else for(const word of wrong)inventories[job].set(J.inspect(net,word).miss,word);
    }
    if(J.jobs.every(k=>result[k]))break;
  }
  return result;
}
const api={make,tryMask};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [src,prior]=process.argv.slice(2),read=f=>require('node:fs').readFileSync(f,'utf8');
    if(!src)throw Error('Use node lines.js sheet.txt [receipt.json]');
    const raw=read(src),proof=prior?JSON.parse(read(prior)):make(raw),report=J.verify(raw,proof);
    console.log(JSON.stringify(prior?report:proof,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.LineSearch=api;
})(globalThis);
