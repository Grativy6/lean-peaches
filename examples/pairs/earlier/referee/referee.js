(function(root){
"use strict";
function canonical(data){
  const {n,w,k,s,m,exact}=data;
  if(![n,w,k,s,m].every(Number.isInteger)||n<0||n>20||w<0||w>n||[k,s,m].some(t=>t<0||t>32)||typeof exact!=='boolean')
    throw Error('Use 0 to 20 seats, no more blanks than seats, and whole-number budgets from 0 to 32.');
  return {n,w,k,s,m,exact};
}
function table(data){
  const question=canonical(data),{n,w,k,s,m,exact}=question,v=n-w;
  const low=Math.max(0,w-s-m),high=Math.min(k,w);
  const floor=exact?0:Math.floor(v/2),base=Math.max(floor,Math.min(v,k-high));
  const rows=[];
  for(let r=low;r<=high;r++){
    const budget=Math.min(v,k-r);
    const mask=Array.from({length:v+1},(_,y)=>Number(y<=budget)+2*Number(v-y<=budget));
    const label=Math.max(floor,budget)-base;
    rows.push({refusals:r,budget,label,mask});
  }
  const blind=rows.length?1+rows[0].label:0;
  const informed=!rows.length?0:exact?
    (rows[0].budget===rows.at(-1).budget?1:
     2*(rows.at(-1).budget+1)<v&&v<2*rows[0].budget?3:2):
    Math.min(blind,2);
  const clique=[];
  for(const row of rows)if(!clique.some(i=>rows[i-low].label===row.label))clique.push(row.refusals);
  return {format:'referee-1',question,blind,informed,clique,rows};
}
function comparison(book,i,j){
  const a=book.rows.find(u=>u.refusals===i),b=book.rows.find(u=>u.refusals===j);
  if(!a||!b)throw Error('Use two available rows.');
  const y=a.mask.findIndex((x,k)=>x!==b.mask[k]&&(book.question.exact||x*b.mask[k]!==0));
  return y<0?null:{yes:y,left:a.mask[y],right:b.mask[y]};
}
const api={canonical,table,comparison};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node referee.js sample.json [receipt.json]');
    const data=read(file),raw=canonical(data.question||data),book=old?read(old):data.question?data:table(raw);
    const result=require('./audit').inspect(raw,book);
    console.log(JSON.stringify(old||data.question?result:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Referee=api;
})(globalThis);
