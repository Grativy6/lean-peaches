'use strict';
const A=require('node:assert/strict'),P=require('./photos'),V=require('./audit');
const rows=require('node:fs').readFileSync(require('node:path').join(__dirname,'results','rows.txt'),'ascii').trim().split('\n');
const pos=(n,x)=>P.range(n).filter(i=>x>>i&1);
const mask=g=>g.reduce((z,i)=>z+(1<<i),0);
let pairs=0,margins=0,albums=0;
const group=new Map();
for(const line of rows){
  const [tag,m,s,x,y,z,a,b,c,d]=line.split(' ').map(Number);
  if(tag===0&&m){
    const q={m,h:1,s,photos:[pos(m,x),pos(m,y)]},r=P.solve(q);
    const result=V.inspect(q,r);
    A.equal(mask(result.surviving),a);A.equal(Number(r.a!==null),b);
    A.equal(Number(P.view(m,s,r.all,r.a).any>0),c);pairs++;
  }
  if(tag===2){
    const g=P.view(m,s,pos(m,y),x);
    const min=sets=>sets.reduce((a,t)=>a.length<=t.length?a:t);
    A.deepEqual([g.actual,g.any],[a,b]);
    A.equal(mask(min(g.rows.map(row=>row.one.includes(x)?row.zero:row.one))),c);
    A.equal(mask(min(g.rows.map(t=>t.one).concat(g.rows.map(t=>t.zero)))),d);
    margins++;
  }
  if(tag===3){
    const key=[m,s,x,y].join('/');
    if(!group.has(key))group.set(key,{m,h:x,s:0,photos:[],omit:[]});
    const g=group.get(key);g.photos[z]=pos(m,a);g.omit[z]=b;
  }
}
for(const raw of group.values()){
  const {omit,...q}=raw,b=P.solve(q);A.equal(V.inspect(q,b).universal,true);
  A.deepEqual(b.omissions.map(x=>mask(x.positions)),omit);albums++;
}
for(let d=1;d<=8;d++)for(let h=1;d*h<=12;h++)for(let s=0;s<=1;s++){
  const q=P.build(d,h,s);A.ok(V.inspect(q,P.solve(q)).universal);
}
const q=require('./sample'),book=P.solve(q);
A.deepEqual(V.inspect(q,book),{surviving:[0],fixed:true,universal:false});
A.throws(()=>V.inspect({...q,h:1},book),/Different/);
A.throws(()=>V.inspect(q,{...book,universal:true}),/guarantee/);
const seat=book.omissions[1].rows[4];A.deepEqual(seat.one,[0]);seat.one=[1];
A.throws(()=>V.inspect(q,book),/witness/);
A.throws(()=>P.solve({...q,photos:[[0,0]]}),/distinct/);
A.throws(()=>P.build(8,3,1),/49 signs/);
A.deepEqual([pairs,margins],[10920,23554]);
console.log('Node',process.version);
console.log('PASS',pairs,'positive-size report pairs,',margins,'exact margin witnesses,',albums,'tight albums, both amounts through size 25. Rejected a same-count false witness, stale exclusion limit, altered guarantee and invalid inputs.');
