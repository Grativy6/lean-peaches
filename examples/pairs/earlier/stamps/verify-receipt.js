// Independent finite verifier. Check the displayed order itself and compute
// the support by assigning each explanation once. No call to the shift solver.
(function(root){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(ok,msg){if(!ok)throw Error(msg)}
function permutation(f,n){
  return Array.isArray(f)&&f.length===n&&new Set(f).size===n&&f.every(x=>Number.isInteger(x)&&0<=x&&x<n);
}
function validate(q){
  const {p,e,mode,link}=q;
  check(Array.isArray(p)&&Array.isArray(e)&&p.length===e.length&&p.length<=8,'Bad record length.');
  for(const ts of [p,e])check(ts.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&(!i||x>=ts[i-1])),'Bad times.');
  check(link===null||permutation(link,p.length),'Links must form a permutation.');
  check(['free','blocks','strict'].includes(mode),'Invalid clock rule.');
}
// For free interleaving each matching permits the full interval from its
// strict through its inclusive score. Only the possible totals enter this DP.
function scores(q){
  const {p,e,mode,link}=q,n=p.length;
  const moments=[...new Set(p.filter(t=>e.includes(t)))];
  const count=mode==='blocks'?1<<moments.length:1;
  const full=(1<<n)-1;
  let all=0;
  for(let order=0;order<count;order++){
    const D=new Uint16Array(1<<n);D[0]=1;
    for(let mask=0;mask<full;mask++)if(D[mask]){
      let i=0;for(let m=mask;m;m&=m-1)i++;
      for(let j=0;j<n;j++)if(!(mask>>j&1)&&(link===null||link[i]===j)){
        let next=D[mask];
        if(p[i]<e[j])next<<=1;
        if(p[i]===e[j]){
          if(mode==='free')next|=next<<1;
          if(mode==='blocks'&&(order>>moments.indexOf(p[i])&1))next<<=1;
        }
        D[mask|1<<j]|=next;
      }
    }
    all|=D[full];
  }
  return all;
}
function inspect(q,w){
  const {p,e,mode,link}=q,n=p.length;
  check(w&&typeof w.order==='string'&&w.order.length===2*n&&/^[EP]*$/.test(w.order),'Bad event word.');
  check(permutation(w.link,n)&&(link===null||same(w.link,link)),'Changed or repeated link.');
  const pp=[],ee=[];
  let last=-1,prior='',turns=0;
  for(const [pos,kind]of [...w.order].entries()){
    const row=kind==='P'?pp:ee;
    const t=(kind==='P'?p:e)[row.length];
    check(Number.isInteger(t)&&last<=t,'This event order changes a recorded time.');
    if(last===t){
      if(kind!==prior)turns++;
      check(mode!=='blocks'||turns<=1,'A block was split.');
      check(mode!=='strict'||prior!=='P'||kind!=='E','Equal timestamps counted as earlier.');
    }else turns=0;
    last=t;prior=kind;row.push(pos);
  }
  const wins=[];
  for(let i=0;i<n;i++)if(pp[i]<ee[w.link[i]])wins.push(i);
  check(wins.length===w.k,'Tally disagrees with the actual pairs.');
  return wins;
}
function review(q,book){
  validate(q);
  check(book.format==='timestamp-1'&&['p','e','mode','link'].every(key=>same(q[key],book.question[key])),'Receipt is for a different question.');
  check(Array.isArray(book.witnesses)&&book.witnesses.length<=q.p.length+1,'Wrong witness list.');
  let seen=0;
  const counts=[],winning=[];
  for(const w of book.witnesses){
    winning.push(inspect(q,w));
    check(!(seen>>w.k&1),'Repeated count.');
    seen|=1<<w.k;counts.push(w.k);
  }
  check(seen===scores(q),'A possible count is missing or a witness is impossible.');
  return {mask:seen,counts,winning};
}
const api={validate,review,inspect,scores};
if(typeof module!=='undefined')module.exports=api;else root.ClockCheck=api;
})(globalThis);
