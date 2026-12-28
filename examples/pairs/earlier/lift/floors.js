// Build observations literally, then color their conflict graph.
(function(root){
"use strict";
function valid(q){
  const {n,times,loss,posted}=q;
  if(!Number.isInteger(n)||n<1||n>12)throw Error('Choose 1–12 floors.');
  if(!Array.isArray(times)||times.length>16||
    times.some((x,i)=>!Number.isSafeInteger(x)||x<0||x>100000||(i>0&&x<times[i-1])))
    throw Error('Give up to 16 ticks from 0 to 100000, in nondecreasing order.');
  if(!Number.isInteger(loss)||loss<0||loss>2)throw Error('Choose zero, one or two losses.');
  if(typeof posted!=='boolean')throw Error('State whether the remaining ticks are known.');
}
function tape(n,ts,i){return ts.map(t=>Math.floor((t+i)/n))}
function records(q){
  valid(q);
  const {n,times,loss,posted}=q,views=new Map();
  function collect(indices){
    const ts=indices.map(i=>times[i]);
    for(let i=0;i<n;i++){
      const word=tape(n,ts,i),key=(posted?ts.join(','):'')+'|'+word.join(',');
      if(!views.has(key))views.set(key,{word,by:new Map()});
      const by=views.get(key).by;
      if(!by.has(i))by.set(i,indices);
    }
  }
  function omit(i,left,selected){
    if(!left)return collect(selected.concat(times.slice(i).map((_,k)=>i+k)));
    if(i===times.length)return;
    omit(i+1,left-1,selected);
    if(times.length-i>left)omit(i+1,left,selected.concat(i));
  }
  omit(0,Math.min(loss,times.length),[]);
  return [...views.values()].sort((a,b)=>b.by.size-a.by.size);
}
function color(neighbors){
  const n=neighbors.length;
  function more(labels,next,cap){
    const floor=labels.length;
    if(floor===n)return labels;
    for(let c=0;c<Math.min(next+1,cap);c++){
      if(labels.some((a,j)=>a===c&&((neighbors[floor]>>j)&1)))continue;
      const answer=more(labels.concat(c),Math.max(c+1,next),cap);
      if(answer)return answer;
    }
    return null;
  }
  for(let k=1;k<=n;k++){const chosen=more([],0,k);if(chosen)return chosen;}
  throw Error('Color search failed');
}
function produce(q){
  const views=records(q),neighbors=Array(q.n).fill(0),proofs=[];
  for(const {word,by}of views)for(const [i,x]of by)for(const [j,y]of by){
    if(j>=i||neighbors[i]>>j&1)continue;
    neighbors[i]|=1<<j;neighbors[j]|=1<<i;
    proofs.push({i,j,left:x,right:y,word});
  }
  const labels=color(neighbors);
  const receipt={format:'lift-1',question:structuredClone(q),proofs,labels};
  return {receipt,views};
}
const api={valid,tape,records,produce};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,saved]=process.argv.slice(2);
    if(!file)throw Error('Use node floors.js sample.json [receipt.json]');
    const read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    const q=read(file),p=saved?read(saved):produce(q).receipt;
    const r=require('./review').review(q,p);
    console.log(JSON.stringify(saved?r:p,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Floors=api;
})(globalThis);
