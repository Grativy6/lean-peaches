// Test return paths on the actual pair tables. The price theorem ensures
// an odd system needing more than four additions cannot be repaired.
(function(root){
"use strict";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function need(p,m){if(!p)throw Error(m)}
function tables(rules,menu){
  return [...rules].map((r,i)=>{
    let bits=Number(r)?6:9;
    for(let x=0;x<2;x++)if(menu>>(2*i+x)&1)bits|=1<<(2*x+(1^x^Number(r)));
    return bits;
  });
}
function extension(rows,i,p){
  // Begin at the head of this pair and cross the other links in order.
  let frontier=1<<(p%2);
  for(let k=1;k<rows.length;k++){
    const cell=rows[(k+i)%rows.length];
    frontier=((frontier&1)?cell&3:0)|((frontier&2)?cell>>2:0);
  }
  return !!(frontier&(1<<(p>>1)));
}
function covers(rows){
  return rows.every((mask,i)=>{
    for(let p=0;p<4;p++)if(mask>>p&1&&!extension(rows,i,p))return false;
    return true;
  });
}
function minimum(q){
  const allowed=[];
  for(let m=q.menu;m;m&=m-1)allowed.push(m&-m);
  for(let n=0;n<=4;n++){
    const answers=[];
    function trial(start,remaining,mask){
      if(!remaining){if(covers(tables(q.rules,mask)))answers.push(mask);return}
      for(let j=start;j<=allowed.length-remaining;j++)trial(j+1,remaining-1,mask|allowed[j]);
    }
    trial(0,n,0);
    if(answers.length)return answers.sort((a,b)=>a-b);
  }
  need(!covers(tables(q.rules,q.menu)),'A larger successful menu needs inspection.');
  return [];
}
function verify(q,report){
  const masks=tables(q.rules,q.menu),n=masks.length;
  let count=0;
  for(let b=0;b<2;b++){
    let counts=[1-b,b];
    for(const m of masks){
      const [x,y]=counts;
      counts=[x*(m&1)+y*(m>>2&1),x*(m>>1&1)+y*(m>>3&1)];
    }
    count+=counts[b];
  }
  need(Array.isArray(report.rows)&&count===report.rows.length&&new Set(report.rows).size===count,'Wrong number of different draws.');
  const pair=(w,i)=>2*Number(w[i])+Number(w[(i+1)%n]);
  for(const w of report.rows)need(typeof w==='string'&&w.length===n&&/^[01]+$/.test(w)&&masks.every((m,i)=>m>>pair(w,i)&1),'Invalid draw.');
  need(report.supported.length===n,'Wrong number of links.');
  let missing=0;
  masks.forEach((mask,i)=>{
    const line=report.supported[i];need(line.length===4,'Wrong table size.');
    for(let p=0;p<4;p++){
      const w=line[p];
      if(!(mask>>p&1))need(w===null,'Invented permission.');
      else if(!extension(masks,i,p)){need(w==='','Impossible pair given a witness.');missing++}
      else need(report.rows.includes(w)&&pair(w,i)===p,'Missing or false witness.');
    }
  });
  return {count,missing};
}
function inspect(q,receipt){
  const {note,...book}=receipt;
  need(note===undefined||typeof note==='string','Use a text note.');
  need(eq(Object.keys(book).sort(),'all format least options question'.split(' ')),'Unexpected fields.');
  need(book.format==='every-pair-1'&&eq(q,book.question),'Different review or menu.');
  const full=verify(q,book.all),options=minimum(q);
  need(eq(options,book.options),'Missing or wrong minimum repair.');
  let price=null;
  if(!options.length)need(book.least===null,'No minimum plan exists.');
  else{
    need(verify({...q,menu:options[0]},book.least).missing===0,'Incomplete minimum.');
    price=options[0].toString(2).split('1').length-1;
  }
  return {...full,price,ways:options.length};
}
if(typeof module!=='undefined')module.exports={inspect,extension,tables,minimum};else root.PairAudit={inspect,extension,tables,minimum};
})(globalThis);
