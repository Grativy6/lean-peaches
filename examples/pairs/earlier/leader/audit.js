// Check roles as explicit seats and reconstruct the alternatives from the labels.
(function(root){
"use strict";
function need(ok,reason){if(!ok)throw Error(reason)}
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
function inspect(question,receipt){
  const {note,...data}=receipt;
  need(note===undefined||typeof note==='string','Use a plain text note.');
  need(data.format==='two-labels-1'&&eq(question,data.question),'Different ring or labels.');
  need(eq(Object.keys(data).sort(),'conflict cross format minimum question table unused'.split(' ')),'Wrong receipt fields.');
  const {n,r,k,vote,review}=question,names=Array.from(vote,(_,i)=>i);
  let w=n+1-r;
  if(2*w>n)w=n;
  let cap=0;
  while((cap+1)*(n+1-r)<=n)cap++;
  const first=names.map(i=>i+1).find(j=>j*w>=n),second=names.map(i=>i+1).find(j=>j*cap>=n);
  need(eq(data.minimum,[first,second]),'Wrong minimum alphabet.');
  const chosen=names.map(i=>names.slice(i).concat(names.slice(0,i)).slice(0,r));
  const F=chosen.map(row=>row.slice(0,k)),H=chosen.map(row=>row.slice(k));
  const fits=(board,i,v)=>typeof board==='string'&&board.length===n&&/^[YN-]+$/.test(board)&&
    H[i].some(x=>board[x]===v)&&names.every(x=>board[x]==='-'||F[i].includes(x)||(H[i].includes(x)&&board[x]===v));
  let badVote=false,badSeat=false;
  for(const i of names)for(const j of names)if(i!==j){
    if(vote[i]===vote[j]&&H[i].some(x=>F[j].includes(x))&&H[j].some(x=>F[i].includes(x)))badVote=true;
    if(review[i]===review[j]&&!chosen[j].slice(1).includes(i))badSeat=true;
  }
  if(badVote){
    const {i,j,board}=data.conflict||{};
    need(names.includes(i)&&names.includes(j)&&vote[i]===vote[j]&&fits(board,i,'Y')&&fits(board,j,'N'),'Need an actual shared board.');
  }else need(data.conflict===null,'Unexpected vote conflict.');
  if(badSeat){
    const {leader:i,prior:j,followers}=data.cross||{};
    need(names.includes(i)&&names.includes(j)&&i!==j&&review[i]===review[j]&&eq(followers,chosen[j].slice(1))&&!followers.includes(i),'Need a legal crossed seating.');
  }else need(data.cross===null,'Unexpected seating conflict.');
  let unused=0;
  for(const x of new Set(vote))for(const y of new Set(review))
    if(!names.some(z=>vote[z]===x&&review[z]===y))unused++;
  need(data.unused===unused,'Wrong unused count.');
  need(data.table.length===n,'Incomplete table.');
  const targets=[];
  for(const i of names){
    const row=data.table[i],x=[],y=[],matches=[];
    for(const j of names){
      if(vote[i]===vote[j])x.push(j);
      if(review[i]===review[j])y.push(j);
      if(vote[i]+review[i]===vote[j]+review[j])matches.push(j);
    }
    need(i===row.i&&eq(x,row.x)&&eq(y,row.y)&&eq(matches,row.matches),'Changed candidate list.');
    if(!badVote&&!badSeat)need(matches.length===1,'Both guarantees require a unique common name.');
    if(matches.length===1&&x.length>1&&y.length>1){
      const [u,v]=row.splice||[];
      need(Array.isArray(row.splice)&&row.splice.length===2&&x.includes(u)&&y.includes(v)&&i!==u&&i!==v&&u!==v,'Missing two different source names.');
      targets.push(i);
    }else need(row.splice===null,'Unjustified third name.');
  }
  return {vote:!badVote,seating:!badSeat,unused,targets};
}
if(typeof module!=='undefined')module.exports={inspect};else root.LabelAudit={inspect};
})(globalThis);
