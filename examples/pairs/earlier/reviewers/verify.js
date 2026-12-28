"use strict";
const A=require('node:assert/strict'),P=require('./pairs'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
const digits=(k,n)=>P.range(n).map(i=>(k>>i)&1).join('');
let f=0,t=0,r=0;
for(const line of rows){
  const [tag,n,x,y,z,b,...seen]=line.split(' ').map(Number);
  if(tag===0){
    const page=j=>[Math.floor(j/3),j%3];
    const g=P.range(3).map(i=>Math.floor(n/(3**i))%3);
    const a=P.fuse(g,Math.floor(x/3),...page(y),...page(z),x%3,...page(b));
    A.deepEqual([a.left,a.right,a.valid,a.accepted].map(Number),seen);
    f++;
  }else if(tag===1){
    const masks=[x,y,z];
    for(let i=0;i<3;i++)for(let j=0;j<4;j++)
      if(masks[i]>>j&1)A.equal(Number(V.extension(masks,i,j)),seen[2+i]>>j&1);
    t++;
  }else{
    const q={rules:digits(x,n),menu:y};
    const plans=P.choose(q);
    A.equal(plans.length,seen[5]);
    A.equal(plans.length?plans[0].toString(2).split('1').length-1:-1,seen[4]);
    if(n<=4||y%211===0){
      const tested=V.inspect(q,P.solve(q));A.equal(tested.count,seen[0]);
      A.equal(Number(!tested.missing),seen[3]);r++;
    }
  }
}
const q=require('./sample'),book=P.solve(q);
A.deepEqual(V.inspect(q,book),{count:4,missing:0,price:3,ways:1});
A.throws(()=>V.inspect({...q,menu:1},book),/Different/);
A.throws(()=>V.inspect(q,{...book,options:[]}),/minimum/);
book.all.supported[0][1]='';A.throws(()=>V.inspect(q,book),/witness/);
A.throws(()=>P.solve({...q,menu:64}),/outside/);
const large={rules:'0000000001',menu:2**20-1};
A.equal(V.inspect(large,P.solve(large)).ways,240);
A.deepEqual([f,t],[52488,4096]);
console.log('Node',process.version);
console.log('PASS',f,'middle checks,',t,'triangle projections, all menu prices and counts,',r,'full code replays, ten links. Rejected stale inputs, missing repair, altered witness and invalid menu.');
