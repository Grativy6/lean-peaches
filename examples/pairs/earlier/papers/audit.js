// Replay separately. Bound the first sale by alternating the signs. Check the
// assignment as actual headlines. A crowded interval proves the lower bound.
(function(root){
"use strict";
function need(ok,msg){if(!ok)throw Error(msg)}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function span(signs){
  let lo=0,hi=signs[0],base=0,dir=1;
  for(const sign of signs){
    if(dir>0)lo=Math.max(lo,-base);else hi=Math.min(hi,base);
    base=sign-base;dir=-dir;
  }
  if(dir===1)need(base===0,'The sign walk misses its start.');
  else{
    need(base%2===0,'The ring would need fractional pies.');
    lo=Math.max(lo,base/2);hi=Math.min(hi,base/2);
  }
  need(lo<=hi,'No nonnegative sale fits the board.');
  return Array.from({length:hi-lo+1},(_,i)=>lo+i);
}
function mark(n,cuts){
  let tag=0,index=0;
  const labels=[];
  for(let r=0;r<n;r++){
    if(cuts[index]===r){tag++;index++}
    labels.push(tag);
  }
  need(index===cuts.length&&labels[0]===0,'A cut is not an internal change.');
  return labels;
}
function review(q,book){
  const {note,...fields}=book;
  need(typeof note==='string'||note===undefined,'A note must be plain text.');
  need(fields.format==='two-papers-1'&&eq(q,book.question),'Different report or inputs.');
  need(eq(Object.keys(fields).sort(),'assignment classes format maxCuts price question sales stop window'.split(' ')),'Wrong receipt fields.');
  const {signs,k,q:budget,cuts}=q;
  const sales=span(signs),n=sales.length;
  need(eq(sales,book.sales),'Wrong possible first sales.');
  const M=Math.max(0,n+1-2*k),size=Math.floor(M/k)*Math.min(k,budget)+Math.min(M%k,budget);
  need(book.maxCuts.length===size,'Wrong maximum.');
  mark(n,book.maxCuts);
  for(let i=0;i<book.maxCuts.length;i++){
    const c=book.maxCuts[i];
    need(c>=k&&c+k<=n&&budget>0&&(i<budget||c-book.maxCuts[i-budget]>=k),'Infeasible maximum.');
  }
  const joint=mark(n,cuts),classes=[];
  for(let i=0;i<=cuts.length;i++)classes.push([joint.indexOf(i),joint.lastIndexOf(i)]);
  need(eq(classes,book.classes),'Wrong joint classes.');
  const outside=cuts.find(c=>Math.min(c,n-c)<k);
  if(outside!==undefined){
    need(book.stop===outside&&book.price===null&&book.window===null&&eq(book.assignment,[]),'Missing protected edge.');
    return {reachable:false,edge:outside};
  }
  const {price,window:w,assignment:p}=book;
  need(book.stop===null&&price===p.length&&price===w.length,'Wrong paper count.');
  need(w.every((c,i)=>cuts.includes(c)&&(!i||c>w[i-1])&&c-w[0]<k),'No such crowded interval.');
  const seen=new Set();
  for(const paper of p){
    const output=mark(n,paper);
    for(const t of new Set(output))need(output.filter(l=>l===t).length>=k,'A paper exposes a short class.');
    for(const i of paper)seen.add(i);
  }
  need(eq([...seen].sort((a,b)=>a-b),cuts),'Papers do not produce these cuts.');
  return {reachable:true,price,withinBudget:price<=budget};
}
if(typeof module!=='undefined')module.exports={review,span};else root.PaperAudit={review,span};
})(globalThis);
