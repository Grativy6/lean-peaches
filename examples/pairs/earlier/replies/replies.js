// List distinct reply orders and carry one actual witness per attained change.
(function(root){
"use strict";
const asc=(a,b)=>a-b;
function canonical(q){
  const {stock,cost,oldStop,newStop,oldBest,drop,rise}=q;
  if(!Array.isArray(stock)||stock.length<4||stock.length>8||stock.some(x=>!Number.isInteger(x)||x<0||x>100))
    throw Error('Use four to eight whole reply values from 0 through 100.');
  if(!Number.isInteger(cost)||cost<1||cost>100)throw Error('Use a cost from 1 to 100.');
  if([oldStop,newStop].some(t=>!Number.isInteger(t)||t<1||t>=stock.length)||Math.abs(oldStop-newStop)<2)
    throw Error('Use two nonoverlapping swap boundaries inside the list.');
  if(!Number.isInteger(oldBest)||oldBest<1||oldBest>800)throw Error('Use a positive old score through 800.');
  if([drop,rise].some(d=>!Number.isInteger(d)||d<2||d>100))
    throw Error('For strict winners each change must be at least two. Use 2–100.');
  return {stock:stock.slice().sort(asc),cost,oldStop,newStop,oldBest,drop,rise};
}
function profile(values,cost){
  const y=[0];for(const x of values)y.push(y.at(-1)+x-cost);return y;
}
function trace(values,cost,swaps){
  const after=values.slice();
  for(const t of swaps)[after[t-1],after[t]]=[after[t],after[t-1]];
  const beforeScores=profile(values,cost),afterScores=profile(after,cost);
  const best=x=>x.flatMap((a,i)=>a===Math.max(...x)?[i]:[]);
  return {before:values.slice(),after,beforeScores,afterScores,old:best(beforeScores),now:best(afterScores)};
}
function search(input){
  const q=canonical(input),{stock,cost,oldStop:i,newStop:j,oldBest,drop,rise}=q;
  const answers=new Map(),prefix=[];
  function visit(used){
    if(prefix.length===stock.length){
      const data=trace(prefix,cost,[i,j]);
      if(data.old.length!==1||data.old[0]!==i||data.now.length!==1||data.now[0]!==j)return;
      if(data.beforeScores[i]!==oldBest||data.beforeScores[i]-data.afterScores[i]!==drop||
        data.afterScores[j]-data.beforeScores[j]!==rise)return;
      const w=data.afterScores[j]-oldBest;
      if(!answers.has(w))answers.set(w,{change:w,count:0,order:prefix.slice()});
      answers.get(w).count++;return;
    }
    for(let s=0;s<stock.length;s++){
      if(used>>s&1)continue;
      if(s>0&&stock[s]===stock[s-1]&&!(used>>(s-1)&1))continue;
      prefix.push(stock[s]);visit(used|1<<s);prefix.pop();
    }
  }
  visit(0);
  return {format:'reply-log-1',question:q,answers:[...answers.values()].sort((p,q)=>p.change-q.change)};
}
function menu(c,values,w){
  if(!Number.isInteger(c)||c<1||c>50||!values.includes(w)||!values.every(x=>Number.isInteger(x)&&Math.abs(x)<c))
     throw Error('Choose at least one integer strictly between the negative and positive cost.');
  const other=values.slice();other.splice(other.indexOf(w),1);
  const increments=[c,c,-c,w,-c,c,-c,...other.flatMap(v=>[-c,v])];
  const data=trace(increments.map(t=>c+t),c,[2,5]);
  if(data.old.join()!=='2'||data.now.join()!=='5'||data.beforeScores[2]!==2*c||
     data.afterScores[5]!==2*c+w)throw Error('Bad construction');
  return data;
}
const api={canonical,profile,trace,search,menu};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [file,prior]=process.argv.slice(2),read=p=>JSON.parse(require('node:fs').readFileSync(p,'utf8'));
    if(!file)throw Error('Use node replies.js sample.json [receipt.json]');
    const q=canonical(read(file)),receipt=prior?read(prior):search(q);
    const result=require('./audit').review(q,receipt);
    console.log(JSON.stringify(prior?result:receipt,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Replies=api;
})(globalThis);
