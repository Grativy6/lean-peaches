// Lists are positions of hidden signs, in sign order.
(function(root){
"use strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const whole=(x,l,r)=>Number.isInteger(x)&&x>=l&&x<=r;
function canonical(data){
  const {m,h,s,photos}=data;
  if(!whole(m,1,25)||!whole(h,1,12)||!whole(s,0,1)||!Array.isArray(photos)||!whole(photos.length,1,8))
    throw Error('Use 1 to 25 signs, 1 to 8 photos, 0 to 11 exclusions and a zero or two correction.');
  if(photos.some(p=>!Array.isArray(p)||!p.every((j,i)=>whole(j,0,m-1)&&(!i||p[i-1]<j))))
    throw Error('List distinct increasing sign numbers in range for each photograph.');
  return {m,h,s,photos:photos.map(p=>p.slice())};
}
const sale=(s,j,i)=>(s+j+i+Number(i>j))%2;
function view(m,s,positions,a){
  const rows=range(m+1).map(i=>{
    const zero=positions.filter(j=>sale(s,j,i)===0),one=positions.filter(j=>sale(s,j,i)===1);
    return {zero,one};
  });
  const rivals=a===null?null:rows.map(({zero,one},i)=>sale(s,a,i)===1?zero:one);
  const least=sets=>Math.min(...sets.map(t=>t.length));
  return {positions,rows,actual:rivals?least(rivals):null,any:least(rows.flatMap(t=>[t.zero,t.one]))};
}
function solve(raw){
  const question=canonical(raw),{m,h,s,photos}=question,d=photos.length;
  const keep=i=>range(m).filter(j=>photos.every((p,r)=>r===i||p.includes(j)));
  const all=keep(d),a=all.length===1?all[0]:null;
  const omissions=range(d).map(i=>view(m,s,keep(i),a));
  const fixed=a!==null&&omissions.every(v=>v.actual>=h),universal=a!==null&&omissions.every(v=>v.any>=h);
  const minimum={signs:1+2*h*d,hidden:1+2*h*(d-1)};
  return {format:'more-clues-1',question,minimum,all,a,omissions,fixed,universal};
}
function build(d,h,s){
  const m=1+2*d*h;
  if(!whole(d,1,8)||!whole(h,1,12)||!whole(m,1,25))throw Error('This minimum would need '+m+' signs. The editor handles up to 25.');
  const photos=range(d).map(i=>range(m).filter(j=>!j||Math.floor((j-1)/(2*h))!==i));
  return canonical({m,h,s,photos});
}
const api={range,canonical,sale,view,solve,build};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node photos.js sample.json [receipt.json]');
    const data=read(file),q=canonical(data.question||data),book=old?read(old):data.question?data:solve(q);
    const result=require('./audit').inspect(q,book);
    console.log(JSON.stringify(old||data.question?result:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Photos=api;
})(globalThis);
