// Count compatible sequences by subsets. A selected subset determines
// the old score, and the posted changes give the entire new score curve.
(function(root){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function need(ok,msg){if(!ok)throw Error(msg)}
function check(data){
  const {stock:v,cost:c,oldStop:i,newStop:j,oldBest:x,drop:d,rise:h}=data;
  need(Array.isArray(v)&&v.length>=4&&v.length<=8&&v.every((z,t)=>Number.isInteger(z)&&z>=0&&z<=100&&(t===0||v[t-1]<=z)),'Use the canonical stock.');
  need([c,i,j,x,d,h].every(Number.isInteger)&&c>0&&c<=100&&x>0&&x<=800&&d>=2&&h>=2&&d<=100&&h<=100,'Invalid amounts.');
  need(Math.min(i,j)>0&&Math.max(i,j)<v.length&&Math.abs(i-j)>1,'Swaps must be separated.');
}
function counts(q){
  check(q);
  const {stock:v,cost:c,oldStop:i,newStop:j,oldBest:x,drop:d,rise:h}=q;
  const n=v.length,total=1<<n,answers=new Map();
  const score=Array(total).fill(0),len=Array(total).fill(0);
  for(let m=1;m<total;m++){
    const r=m&(m-1),k=31-Math.clz32(m^r);
    score[m]=score[r]+v[k]-c;len[m]=len[r]+1;
  }
  const candidates=new Set(score.filter((_,m)=>len[m]===j).map(s=>s+h));
  for(const y of candidates){
    if(y<=0)continue;
    const dp=Array.from({length:total},()=>Array(n+1).fill(0));dp[0][n]=1;
    for(let m=0;m<total-1;m++){
      const k=len[m]+1;
      for(let pos=0;pos<n;pos++){
        if(m>>pos&1)continue;
        if(pos&&v[pos]===v[pos-1]&&!(m>>(pos-1)&1))continue;
        const next=m|1<<pos,old=score[next],now=old+(k===i?-d:k===j?h:0);
        if(k===i?old!==x:old>=x)continue;
        if(k===j?now!==y:now>=y)continue;
        for(let last=0;last<=n;last++){
          if(!dp[m][last])continue;
          if(k===i+1&&v[last]-v[pos]!==d)continue;
          if(k===j+1&&v[pos]-v[last]!==h)continue;
          dp[next][pos]+=dp[m][last];
        }
      }
    }
    const hits=dp[total-1].reduce((a,b)=>a+b,0);
    if(hits)answers.set(y-x,hits);
  }
  return answers;
}
function inspect(q,order,w){
  const {stock:v,cost:c,oldStop:i,newStop:j,oldBest:x,drop:d,rise:h}=q;
  need(Array.isArray(order)&&same(order.slice().sort((a,b)=>a-b),v),'Different reply inventory.');
  const old=[0];for(const a of order)old.push(old.at(-1)+a-c);
  const now=old.slice();
  for(const t of [i,j])now[t]=now[t-1]+now[t+1]-now[t];
  need(old[i]===x&&old.every((a,t)=>t===i||a<x),'Wrong old optimum.');
  need(now[j]===x+w&&now.every((a,t)=>t===j||a<x+w),'Wrong new optimum.');
  need(old[i]-now[i]===d&&now[j]-old[j]===h,'The changes do not match.');
  const k=w+Math.floor(d/2)-1,capacity=Math.floor(d/2)+Math.floor(h/2)-1;
  need(k>=0&&k<capacity&&old[j]+h-x===w,'Price or result outside the proved bounds.');
  return {old,now,label:k};
}
function review(q,ticket){
  check(q);
  need(ticket.format==='reply-log-1'&&Object.keys(q).every(key=>same(q[key],ticket.question[key])),
    'This receipt belongs to another log.');
  const expected=counts(q);
  need(Array.isArray(ticket.answers)&&ticket.answers.length===expected.size,'Missing or extra outcome.');
  let total=0;
  const outcomes=ticket.answers.map(({change,count,order})=>{
    need(expected.has(change)&&count===expected.get(change),'A change or its multiplicity is wrong.');
    expected.delete(change);total+=count;
    return {change,count,...inspect(q,order,change)};
  });
  return {total,outcomes};
}
if(typeof module!=='undefined')module.exports={check,counts,inspect,review};else root.Report={check,counts,inspect,review};
})(globalThis);
