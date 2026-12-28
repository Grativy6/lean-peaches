// A verifier for the original inequalities. No reachability algorithm here.
(function(root){
"use strict";
function need(b,message){if(!b)throw Error(message)}
function read(raw){
  const lines=raw.trim().split(/\r?\n/).map(x=>x.trim());
  const word=lines.shift();
  need(/^[01]{1,128}$/.test(word),'First line needs 1 to 128 switches written as 0 and 1.');
  need(lines.length<=12,'Use up to 12 report lines.');
  const sum=(text,i=0,j=text.length)=>text.slice(i,j).split('1').length-1;
  const n=word.length;
  const rows=lines.map((s,x)=>{
    const fields=s.split(/\s+/);
    need(fields.length===4&&fields.every(y=>/^\d{1,3}$/.test(y)),'Report '+(x+1)+' needs four whole numbers.');
    const [i,j,l,u]=fields.map(Number);
    need(i<=j&&j<=n&&l<=u&&u<=j-i,'Check cuts and bounds on report '+(x+1)+'.');
    const actual=sum(word,i,j);
    need(l<=actual&&actual<=u,'Report '+(x+1)+' disagrees with the reference.');
    return [i,j,l,u];
  });
  return {rows,n,word,target:sum(word)};
}
function size(x){let n=0;while(x){x&=x-1;n++}return n}
function labels(net,mask){return net.rows.flatMap((_,i)=>mask>>i&1?[i+1]:[])}
function inspect(net,word){
  need(typeof word==='string'&&word.length===net.n&&/^[01]+$/.test(word),'Wrong setting format.');
  const sum=(i,j)=>word.slice(i,j).split('1').length-1;
  let miss=0;
  net.rows.forEach(([i,j,l,u],x)=>{
    const count=sum(i,j);
    if(count<l||count>u)miss|=1<<x;
  });
  return {value:sum(0,net.n),miss};
}
function path(net,mask,way,isUp){
  let cut=isUp?0:net.n,cost=0;
  need(Array.isArray(way)&&way.length<=net.n,'Expected a simple path.');
  for(const step of way){
    need(Array.isArray(step)&&step.length===2&&step.every(Number.isSafeInteger),'Bad path step.');
    const [to,id]=step;
    need(0<=to&&to<=net.n&&id>=0&&id<=net.rows.length,'Bad endpoint or line.');
    if(id===0){
      need(Math.abs(to-cut)===1,'Free steps cross one switch.');
      cost+=Number(to>cut);
    }else{
      need(mask>>(id-1)&1,'That line has not been bought.');
      const [i,j,l,u]=net.rows[id-1];
      if(i===cut&&to===j)cost+=u;
      else{need(j===cut&&to===i,'Wrong section.');cost-=l}
    }
    cut=to;
  }
  need(cut===(isUp?net.n:0)&&cost===(isUp?net.target:-net.target),'Path has the wrong endpoint or bill.');
}
const jobs=['lower','upper','joint'];
function contrary(job,value,k){return job==='joint'?value!==k:job==='upper'?value>k:value<k}
function verifyJob(net,job,ticket){
  const t=net.rows.length;
  if(ticket.mask===null){
    const rival=inspect(net,ticket.rival);
    need(rival.miss===0&&contrary(job,rival.value,net.target),'The full-sheet objection fails.');
    return {price:null,rival:ticket.rival};
  }
  const {mask,words}=ticket;
  need(Number.isInteger(mask)&&mask>=0&&mask<(1<<t),'Bad selection.');
  if(job!=='upper')path(net,mask,ticket.lower,false);
  if(job!=='lower')path(net,mask,ticket.upper,true);
  const price=size(mask);
  need(Array.isArray(words)&&words.length<=1<<t,'Expected a list of challenges.');
  let seen=0,separate=true;
  const objections=words.map(w=>{
    const r=inspect(net,w);
    need(contrary(job,r.value,net.target)&&!!(r.miss&mask),'This setting is no objection.');
    if(seen&r.miss)separate=false;
    seen|=r.miss;
    return {...r,word:w,lines:labels(net,r.miss)};
  });
  if(separate&&words.length>=price)need(words.length===price,'Too many disjoint objections.');
  else if(price){
    // A smaller purchase can be extended to exactly price-1 positions for free in this test.
    for(let a=0;a<1<<t;a++)if(size(a)===price-1){
      need(objections.some(r=>!(r.miss&a)),'A smaller selection still needs checking.');
    }
  }
  return {price,chosen:labels(net,mask),separate,objections};
}
function verify(raw,proof){
  const net=read(raw);
  need(proof.format==='shared-lines-1'&&proof.word===net.word&&
    JSON.stringify(proof.rows)===JSON.stringify(net.rows),'This receipt belongs to a different sheet.');
  return Object.fromEntries(jobs.map(job=>[job,verifyJob(net,job,proof[job])]));
}
const api={read,labels,size,inspect,path,verify,contrary,jobs};
if(typeof module!=='undefined')module.exports=api;else root.LineJudge=api;
})(globalThis);
