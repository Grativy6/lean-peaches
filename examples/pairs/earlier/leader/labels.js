// A label is one character per name. The officer and reviewers use separate codes.
(function(root){
"use strict";
const seq=n=>Array.from({length:n},(_,i)=>i);
const abc='ABCDEFGHIJKL';
const digits='0123456789AB';
function canonical(data){
  const {n,r,k,vote,review}=data;
  if(![n,r,k].every(Number.isInteger)||n<2||n>12||r<2||r>n||k<1||k>=r)
    throw Error('Use 2 to 12 names, at least two seats within the ring, and 1 to seats minus 1 unrestricted positions.');
  for(const word of [vote,review]){
    if(typeof word!=='string'||word.length!==n||!/^[a-zA-Z0-9]+$/.test(word))
      throw Error('Give each desk exactly '+n+' letters or digits, one per name.');
  }
  return {n,r,k,vote,review};
}
function minimum(n,r){
  const h=n+1-r,cap=Math.floor(n/h);
  return [2*h>n?1:Math.ceil(n/h),Math.ceil(n/cap)];
}
function example(n,r,k){
  canonical({n,r,k,vote:'x'.repeat(n>=2&&n<=12?n:0),review:'x'.repeat(n>=2&&n<=12?n:0)});
  const [m]=minimum(n,r),s=Math.floor(n/(n+1-r));
  const vote=seq(n).map(i=>digits[Math.floor(i*m/n)]).join('');
  const review=seq(n).map(i=>digits[Math.floor(((i*s)%n)/s)]).join('');
  return {n,r,k,vote,review};
}
function assess(raw){
  const question=canonical(raw),{n,r,k,vote:a,review:b}=question,h=n+1-r;
  const names=seq(n);
  let conflict=null,cross=null;
  for(const i of names)for(const j of names)if(i<j){
    if(Math.min(j-i,n-j+i)>=h){
      if(!conflict&&a[i]===a[j]){
        const role=(s,x)=>(x-s+n)%n;
        const board=names.map(x=>{
          const p=role(i,x),q=role(j,x);
          if(k<=p&&p<r&&q<k)return 'Y';
          if(k<=q&&q<r&&p<k)return 'N';
          return '-';
        }).join('');
        conflict={i,j,board};
      }
    }else if(!cross&&b[i]===b[j]){
      const [leader,prior]=j-i<h?[i,j]:[j,i];
      cross={leader,prior,followers:seq(r-1).map(d=>(prior+1+d)%n)};
    }
  }
  const table=names.map(i=>{
    const x=names.filter(j=>a[j]===a[i]),y=names.filter(j=>b[j]===b[i]);
    const matches=x.filter(j=>y.includes(j));
    const other=x.find(j=>j!==i),alt=y.find(j=>j!==i);
    return {i,x,y,matches,splice:matches.length===1&&other!==undefined&&alt!==undefined?[other,alt]:null};
  });
  const unused=new Set(a).size*new Set(b).size-new Set(names.map(i=>a[i]+b[i])).size;
  return {format:'two-labels-1',question,minimum:minimum(n,r),conflict,cross,unused,table};
}
function join(data,x,y){
  const {n,vote,review}=data.question;
  if(![x,y].every(i=>Number.isInteger(i)&&i>=0&&i<n))throw Error('Choose two names from this ring.');
  return seq(n).filter(z=>vote[x]===vote[z]&&review[y]===review[z]);
}
const api={abc,seq,canonical,minimum,example,assess,join};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node labels.js sample.json [receipt.json]');
    const data=read(file),raw=canonical(data.question||data),book=old?read(old):data.question?data:assess(raw);
    const result=require('./audit').inspect(raw,book);
    console.log(JSON.stringify(old||data.question?result:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Labels=api;
})(globalThis);
