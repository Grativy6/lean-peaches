// Verify each pair by counting common readings, without enumerating loss patterns.
// A separate solver minimizes the number of independent groups covering the floors.
(function(root){
"use strict";
function need(ok,msg){if(!ok)throw Error(msg)}
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function common(a,b,posted){
  if(posted)return a.reduce((s,x,i)=>s+Number(x===b[i]),0);
  let s=0,i=0,j=0;
  while(i<a.length&&j<b.length){
    const x=a[i],y=b[j];
    if(x===y)s++;
    if(x<=y)i++;
    if(y<=x)j++;
  }
  return s;
}
function cheapest(edges){
  const all=(1<<edges.length)-1;
  const free=new Uint8Array(all+1),k=new Uint8Array(all+1);free[0]=1;
  for(let s=1;s<=all;s++){
    const bit=s&-s,i=31-Math.clz32(bit);
    free[s]=Number(free[s^bit]&&!(edges[i]&s));
    if(free[s]){k[s]=1;continue}
    k[s]=edges.length;
    // Take the independent group containing the first remaining floor.
    for(let u=s;u;u=(u-1)&s)if((u&bit)&&free[u])k[s]=Math.min(k[s],1+k[s^u]);
  }
  return k[all];
}
function review(q,book){
  const {n,times,loss,posted}=q;
  need(Number.isInteger(n)&&1<=n&&n<=12&&Number.isInteger(loss)&&loss>=0&&loss<=2&&typeof posted==='boolean','Unsupported question.');
  need(Array.isArray(times)&&times.length<=16&&times.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&x<=100000&&(!i||x>=times[i-1])),'Unsupported schedule.');
  need(book.format==='lift-1'&&['n','times','loss','posted'].every(k=>equal(q[k],book.question[k])),'This receipt belongs to another question.');
  const traces=Array.from({length:n},(_,i)=>times.map(t=>Math.trunc((i+t)/n)));
  const {proofs,labels}=book,edges=Array(n).fill(0);
  need(Array.isArray(proofs)&&proofs.length<=n*(n-1)/2,'Invalid witness count.');
  function visible(row,a){
    need(Array.isArray(a)&&a.length<=times.length&&a.length+loss>=times.length&&
      a.every((v,k)=>Number.isInteger(v)&&v>=0&&v<times.length&&(!k||v>a[k-1])),'Bad surviving indices.');
    return a.map(x=>row[x]);
  }
  for(const {i,j,left,right,word}of proofs){
    need(Number.isInteger(i)&&Number.isInteger(j)&&0<=j&&j<i&&i<n&&!(edges[i]>>j&1),'Invalid pair.');
    need(equal(visible(traces[i],left),word)&&equal(visible(traces[j],right),word),'The alleged readings differ.');
    if(posted)need(equal(visible(times,left),visible(times,right)),'The alleged clocks differ.');
    edges[i]|=1<<j;edges[j]|=1<<i;
  }
  for(let i=1;i<n;i++)for(let j=0;j<i;j++){
    const hit=common(traces[i],traces[j],posted)+loss>=times.length;
    need(hit===Boolean(edges[i]>>j&1),'Check the conflict between '+j+' and '+i+'.');
  }
  const price=cheapest(edges);
  need(Array.isArray(labels)&&labels.length===n&&labels.every(x=>Number.isInteger(x)&&0<=x&&x<price),'Invalid alphabet.');
  need(proofs.every(({i,j})=>labels[i]!==labels[j]),'Two tied floors received the same label.');
  let residue=1;
  while(proofs.some(({i,j})=>(i-j)%residue===0))residue++;
  if(posted)need(residue===price,'Check the known-clock rule.');
  return {price,residue,edges};
}
if(typeof module!=='undefined')module.exports={review};else root.CheckLift={review};
})(globalThis);
