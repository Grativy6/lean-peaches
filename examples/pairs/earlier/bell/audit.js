// Check the offered plans against the readings, then establish optimality
// independently by one circular sweep for each possible first book.
(function(root){
"use strict";
const check=(p,m)=>{if(!p)throw Error(m)};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cost=t=>t<2?0:Math.ceil(Math.log2(t));
function expected(n,rows,amountOnly){
  if(rows.length<2||amountOnly&&new Set(rows.map(x=>x.amount)).size===1)return [0,0];
  let fixed=n,adaptive=n;
  for(let i=0;i<n;i++){
    const intervals=[];
    let max=0;
    for(const ans of [0,1]){
      let prev=-1,last,runs=0;
      for(let j=0;j<n;j++){
        const x=rows.find(w=>w.sign===(i+j)%n&&w.read(i)===ans);
        if(!x)continue;
        if(prev<0)runs=1;
        else if(!amountOnly||x.amount!==last){runs++;intervals.push([prev+1,j])}
        prev=j;last=x.amount;
      }
      max=Math.max(max,runs);
    }
    let end=0,books=1;
    for(const [l,r]of intervals.sort((a,b)=>a[1]-b[1]))if(l>end){books++;end=r}
    fixed=Math.min(fixed,books);
    adaptive=Math.min(adaptive,1+cost(max));
  }
  return [fixed,adaptive];
}
function inspect(q,receipt){
  const {note,...book}=receipt;
  check(note===undefined||typeof note==='string','Notes are text.');
  check(same(Object.keys(book).sort(),'amount both format gaps ledger privacy question two zero'.split(' ')),'Unexpected fields.');
  check(book.format==='bell-1'&&same(book.question,q),'Different ring or allowed pairs.');
  const {n,low,high}=q;
  const places=Array.from({length:n},(_,i)=>i);
  const sets=[low,high].map((xs,s)=>xs.map(sign=>({sign,amount:2*s,read:i=>s^(((sign+n-i)%n)&1)})));
  const all=sets.flat(),points=places.filter(j=>low.includes(j)||high.includes(j));
  const gaps=points.map((x,i)=>i+1===points.length?n+points[0]-x:points[i+1]-x);
  check(same(book.gaps,gaps)&&book.both===same(low,high),'Changed gap list or scope.');
  check(same(book.privacy,sets.map(g=>places.every(j=>new Set(g.map(w=>w.read(j))).size===2))),'Changed privacy.');
  const results={};
  for(const [part,rows]of [['amount',all],['ledger',all],['zero',sets[0]],['two',sets[1]]]){
    const plan=book[part];
    if(!rows.length){check(plan===null,'An impossible announcement has no plan.');continue}
    const amountOnly=part==='amount',key=w=>amountOnly?w.amount:w.sign+'/'+w.amount;
    const verdict=new Map();
    check(plan.fixed.every(i=>places.includes(i)),'Invalid fixed query.');
    for(const w of rows){
      const word=plan.fixed.map(i=>w.read(i)).join('');
      if(verdict.has(word))check(verdict.get(word)===key(w),'Fixed plan fails to distinguish a pair.');
      verdict.set(word,key(w));
    }
    function visit(t,live){
      check(live.length,'Unreachable branch in certificate.');
      if(t.depth===0){
        check(!('book'in t)&&live.every(w=>key(w)===t.answer),'Wrong decision at a leaf.');
        return 0;
      }
      check(places.includes(t.book),'Unknown book.');
      const height=1+Math.max(visit(t.zero,live.filter(w=>w.read(t.book)===0)),visit(t.one,live.filter(w=>w.read(t.book)===1)));
      check(height===t.depth,'Incorrect depth.');return height;
    }
    const actual=[plan.fixed.length,visit(plan.tree,rows)];
    check(same(actual,expected(n,rows,amountOnly)),'A shorter strategy is available or the price readers disagree.');
    results[part]=actual;
  }
  if(book.both){
    const R=gaps.filter(t=>t%2).length;
    check(same(results.amount,[R,1+cost(R)]),'Odd-gap price failed.');
  }
  return results;
}
if(typeof module!=='undefined')module.exports={inspect};else root.GapAudit={inspect};
})(globalThis);
