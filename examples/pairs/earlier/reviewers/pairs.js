// One bit per link and input. A set bit enables the other output as an option.
(function(root){
"use strict";
const alphabet='ABCDEFGHIJ';
const range=n=>Array.from({length:n},(_,i)=>i);
function canonical(raw){
  const {rules,menu}=raw;
  if(typeof rules!=='string'||!/^[01]{1,10}$/.test(rules))
    throw Error('Use one to ten same-or-different links.');
  if(!Number.isInteger(menu)||menu<0||menu>=4**rules.length)
    throw Error('Extra pair lies outside the ring.');
  return {rules,menu};
}
function outputs(q){
  const n=q.rules.length,rows=[],pairMask=Array(n).fill(0);
  for(let v=0;v<1<<n;v++){
    const word=v.toString(2).padStart(n,'0');
    const pairs=range(n).map(i=>2*Number(word[i])+Number(word[(i+1)%n]));
    if(!pairs.every((p,i)=>((p>>1)^(p&1))===Number(q.rules[i])||q.menu>>(2*i+(p>>1))&1))continue;
    rows.push(word);pairs.forEach((p,i)=>pairMask[i]|=1<<p);
  }
  const supported=range(n).map(i=>range(4).map(p=>{
    if(!((p>>1)^(p&1)^Number(q.rules[i]))||q.menu>>(2*i+(p>>1))&1){
      if(!(pairMask[i]>>p&1))return '';
      return rows.find(w=>2*Number(w[i])+Number(w[(i+1)%n])===p);
    }
    return null;
  }));
  return {rows,supported};
}
function choose(raw){
  const {rules,menu}=canonical(raw);
  let phase=0;
  const codes=[];
  for(const [i,z]of Array.from(rules).entries()){
    codes.push([0,1].map(x=>menu&(1<<(2*i+(x^phase)))));
    phase^=Number(z);
  }
  if(phase===0)return [0];
  const sets=[];
  for(let j=1;j<codes.length-1;j++)for(let i=0;i<j;i++)for(let k=j+1;k<codes.length;k++)
    for(const x of [0,1]){
      const a=codes[i][x],b=codes[j][1-x],c=codes[k][x];
      if(a&&b&&c)sets.push(a|b|c);
    }
  if(!sets.length){
    const doubled=codes.filter(([x,y])=>x&&y).map(([x,y])=>x|y);
    doubled.forEach((m,j)=>doubled.slice(0,j).forEach(a=>sets.push(a|m)));
  }
  return sets.sort((a,b)=>a-b);
}
function solve(raw){
  const question=canonical(raw),options=choose(question),all=outputs(question);
  return {format:'every-pair-1',question,options,all,
    least:options.length?outputs({...question,menu:options[0]}):null};
}
function fuse(g,a,e,x,f,y,c,d,z){
  const pack=(i,j)=>(i+j)**2+j;
  const left=g[a]===x,right=g[y]===c,raw=pack(f,y),valid=e===d&&x===z&&pack(d,z)===raw;
  return {left,right,raw,valid,accepted:left&&right&&valid};
}
const api={alphabet,range,canonical,outputs,choose,solve,fuse};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,old]=process.argv.slice(2),read=f=>JSON.parse(require('node:fs').readFileSync(f,'utf8'));
    if(!file)throw Error('Use node pairs.js sample.json [receipt.json]');
    const data=read(file),q=canonical(data.question||data),book=old?read(old):data.question?data:solve(q);
    const result=require('./audit').inspect(q,book);
    console.log(JSON.stringify(old||data.question?result:book,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Pairs=api;
})(globalThis);
