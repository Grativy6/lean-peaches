// Construct a mark table and a lower-bound witness list for the chosen allowance.
(function(root){
"use strict";
function scheme(d,n){
  if(!Number.isInteger(d)||!Number.isInteger(n)||d<0||n<1||d>24||n>32)throw Error('Use 0–24 losses and 1–32 trials.');
  const L=d+1,h=Math.min(n,L),t=Math.floor(h/2),size=h*L-Math.floor(h*h/2);
  const rows=[],cells=[];
  for(let y=0;y<=n;y++){
    if(h%2===1)rows.push([0,size,((2*L-h)*y)%size]);
    else{
      const width=2*(L-t);
      rows.push([(y%t)*width,width,(L-t)*(Math.floor(y/t)%2)]);
    }
    if(y<h)for(let x=Math.abs(y-t);x<L-Math.abs(y-t);x++)cells.push([x,y]);
  }
  return {size,rows,cells};
}
function imprint(plan,x,y){
  const [base,period,shift]=plan.rows[y];
  return base+(x+shift)%period;
}
function search(question){
  const {budget:d,sales:s,trials,mark}=question;
  const n=trials.length,g=trials.split('_').length-1,f=trials.split('F').length-1;
  const plan=scheme(d,n);
  let shortages=null;
  if(g<=d&&g<n){
    for(let j=0;j<=d-g;j++)for(let k=0;k<=g;k++)
      if(imprint(plan,s+j,f+k)===mark){
        if(shortages)throw Error('Two readings survived.');
        shortages=[j,k];
      }
  }
  return {format:'roster-1',question:{...question},plan,shortages};
}
const api={scheme,imprint,search};
if(typeof module!=='undefined'){
  module.exports=api;
  if(require.main===module)try{
    const [path,prior]=process.argv.slice(2);
    if(!path)throw Error('Use node roster.js sample.json [proof.json]');
    const load=p=>JSON.parse(require('node:fs').readFileSync(p,'utf8'));
    const inspector=require('./inspect'),q=load(path);
    inspector.validate(q);
    const proof=prior?load(prior):search(q),answer=inspector.review(q,proof);
    console.log(JSON.stringify(prior?answer:proof,null,2));
  }catch(e){console.error(e.message);process.exitCode=1}
}else root.Roster=api;
})(globalThis);
