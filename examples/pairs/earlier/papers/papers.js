// Read a labeled ring by trying each possible sale at its first stall.
(function(root){
"use strict";
function must(b,message){if(!b)throw Error(message)}
const whole=(x,a,b)=>Number.isInteger(x)&&x>=a&&x<=b;
const range=n=>Array.from({length:n},(_,i)=>i);
function books(signs){
  must(Array.isArray(signs)&&whole(signs.length,1,10)&&signs.every(s=>whole(s,0,30)),
    'Enter 1 to 10 whole sign totals from 0 to 30.');
  const fair=[];
  for(let t=0;t<=signs[0];t++){
    const book=[t];
    for(const sign of signs)book.push(sign-book.at(-1));
    if(book.pop()===t&&book.every(x=>x>=0))fair.push(book);
  }
  return fair;
}
function canonical(raw){
  const {signs,k,q,cuts}=raw;
  const n=books(signs).length;
  must(n>0,'No ledger fits this board. Check the signs before choosing headlines.');
  must(whole(k,1,n),'This board has '+n+' possible '+(n===1?'ledger.':'ledgers.')+' Choose a minimum from 1 to '+n+'.');
  must(whole(q,0,31),'Choose a paper budget from 0 to 31.');
  must(Array.isArray(cuts)&&cuts.every((c,i)=>whole(c,1,n-1)&&(!i||c>cuts[i-1])),
    'List distinct increasing cut ranks inside the '+n+' ledgers, or clear the cuts.');
  return {signs:[...signs],k,q,cuts:[...cuts]};
}
function maximum(n,k,q){
  const edges=range(Math.max(0,n-2*k+1)).map(i=>i+k);
  return edges.filter(i=>i%k<q);
}
function spans(n,cuts){
  const edges=[0,...cuts,n];
  return edges.slice(1).map((v,i)=>[edges[i],v-1]);
}
function plan(raw){
  const question=canonical(raw),{signs,k,q,cuts}=question;
  const sales=books(signs).map(row=>row[0]),n=sales.length;
  const maxCuts=maximum(n,k,q),classes=spans(n,cuts);
  const base={format:'two-papers-1',question,sales,maxCuts,classes};
  const bad=cuts.find(c=>c<k||c>n-k);
  if(bad!==undefined)return {...base,stop:bad,price:null,window:null,assignment:[]};
  let window=[],price=0;
  for(const i of cuts){
    const inside=cuts.filter(t=>i<=t&&t<i+k);
    if(inside.length>price){price=inside.length;window=inside}
  }
  const assignment=range(price).map(j=>cuts.filter((_,i)=>i%price===j));
  return {...base,stop:null,price,window,assignment};
}
function story(){
  return books([4,4,4,4,4,4]).map(row=>({row,left:Number(row[0]+row[2]>=6),right:Number(row[1]+row[3]>=6)}));
}
const api={books,canonical,plan,maximum,spans,story};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,prior]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node papers.js sample.json [saved-result.json]');
    const data=read(file),q=canonical(data.question||data),book=prior?read(prior):data.question?data:plan(q);
    const report=require('./audit').review(q,book);
    console.log(JSON.stringify(prior||data.question?report:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Fair=api;
})(globalThis);
