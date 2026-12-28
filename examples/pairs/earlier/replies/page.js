"use strict";
const sample={"stock":[0,0,1,2,3,3,4,4],"cost":2,"oldStop":2,"newStop":5,"oldBest":3,"drop":4,"rise":4};
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,s)=>$(id).textContent=s;
function tag(type,content='',style=''){const n=document.createElement(type);n.textContent=content;n.className=style;return n}
const show=x=>x>0?'+'+x:String(x).replace('-','−');
const series=a=>a.map(v=>String(v).replace('-','−')).join('  ');
function choose(which,x){for(const c of $(which).children)c.setAttribute('aria-pressed',String(c.dataset.key===String(x)))}
function button(id,name,key,fn){
  const b=tag('button',name,'soft');b.dataset.key=key;
  b.onclick=fn;$(id).append(b);return b;
}
function numbers(box,name,values,style=()=>'',format=String){
  const row=tag('div','','numbers');
  row.style.setProperty('--n',values.length);row.append(tag('b',name));
  values.forEach((v,t)=>row.append(tag('span',format(v).replace('-','−'),style(t,v))));
  box.append(row);
}
const preview=Replies.search(sample),checked=Report.review(sample,preview);
const positions=Array.from({length:9},(_,i)=>i);
numbers($('deltas'),'Stop',positions);
numbers($('deltas'),'Change',positions.map(t=>t===2?-4:t===5?4:0),(i,x)=>x<0?'loss':x>0?'gain':'',show);
function draw(w){
  const index=preview.answers.findIndex(a=>a.change===w),order=preview.answers[index].order;
  const r=Replies.trace(order,2,[2,5]);
  choose('pick',w);
  const box=$('trace');box.replaceChildren();
  const grid=tag('div','','strip');
  numbers(grid,'Stop',positions);
  numbers(grid,'Old values',['·',...order]);
  numbers(grid,'New values',['·',...r.after]);
  numbers(grid,'Old net',r.beforeScores,i=>i===2?'peak':i===5?'read':'');
  numbers(grid,'New net',r.afterScores,i=>i===5?'peak':'');
  box.append(grid,tag('b','Best net · 3 → '+(3+w)+' ('+show(w)+')'));
  put('extra','The dark cells are the best stops. One more reading settles this case. The old score at stop 5 was '+r.beforeScores[5]+'. Add 4 to get '+(3+w)+'.');
}
for(const a of preview.answers)button('pick',a.change===0?'Tie':a.change<0?'Loss':'Gain',a.change,()=>draw(a.change));
for(const b of all('[data-guess]'))b.onclick=()=>{
  for(const other of all('[data-guess]'))other.setAttribute('aria-pressed',String(b===other));
  $('answer').hidden=false;
  put('decision',(b.dataset.guess==='all'?'Right. ':'')+'All three fit the report. There are '+checked.total+' compatible original orders, two per outcome.');
  draw(({up:1,same:0,down:-1,all:-1})[b.dataset.guess]);
};
$('reset').onclick=()=>{
  $('answer').hidden=true;for(const other of all('[data-guess]'))other.removeAttribute('aria-pressed');
  all('[data-guess]')[0].focus();
};
let selected=[-2,0,1],charge=3;
function illustrate(w){
  const z=Replies.menu(charge,selected,w);
  choose('witnesses',w);
  $('examples').replaceChildren(tag('b','Best stops · 2 → 5. Best score · '+z.beforeScores[2]+' → '+z.afterScores[5]+'.'),
    tag('p','Before · '+series(z.before),'mono'),tag('p','After · '+series(z.after),'mono'),
    tag('p','The same two swaps always change the scores by −'+(2*charge)+' and +'+(2*charge)+'. Only the order of the original pile varies.'));
}
function build(){
  put('price',charge);
  $('chips').replaceChildren();$('witnesses').replaceChildren();
  for(let w=1-charge;w<charge;w++){
    const on=selected.includes(w);
    const chip=button('chips',show(w),w,()=>{
      selected=on?selected.filter(x=>x!==w):[...selected,w].sort((a,b)=>a-b);
      build();all('#chips button').find(b=>Number(b.dataset.key)===w)?.focus();
    });
    chip.disabled=on&&selected.length===1;chip.setAttribute('aria-pressed',String(on));
  }
  const z=Replies.menu(charge,selected,selected[0]);
  put('stock','One common pile · '+series(z.before.slice().sort((a,b)=>a-b)));
  for(const w of selected)button('witnesses','Show '+show(w),w,()=>illustrate(w));
  illustrate(selected[0]);
}
$('toll').oninput=()=>{charge=Number($('toll').value);selected=charge===1?[0]:[1-charge,charge-1];build()};build();
const fields=['cost','oldStop','newStop','oldBest','drop','rise'];
function read(){
  const raw=$('list').value.trim();
  const stock=raw?raw.split(/\s+/).map(x=>/^\d+$/.test(x)?Number(x):-1):[];
  return Replies.canonical({stock,...Object.fromEntries(fields.map(id=>[id,$(id).valueAsNumber]))});
}
let prior=null,current=null;
function message(s,bad=false){put('message',s);$('message').classList.toggle('error',bad)}
function stale(){current=null;$('proof').hidden=true;message('Check the current log before saving.')}
for(const id of [...fields,'list'])$(id).oninput=stale;
function inspect(use){
  stale();
  try{
    const q=read();
    if(use&&!prior)throw Error('Check one log first.');
    const book=use?prior:Replies.search(q),report=Report.review(q,book);
    const results=report.outcomes.slice().sort((a,b)=>a.change-b.change),names=results.map(v=>show(v.change));
    message((use?'Prior receipt checks. ':'')+(report.total===0?'No compatible original order.':
      report.total+' compatible '+(report.total===1?'order':'orders')+'. Possible changes · '+names.join(', ')+'.'));
    $('choices').replaceChildren();$('detail').replaceChildren();
    const cap=Math.floor(q.drop/2)+Math.floor(q.rise/2)-1;
    function display(item){
      choose('choices',item.change);
      const order=book.answers.find(row=>row.change===item.change).order;
      const s=Replies.trace(order,q.cost,[q.oldStop,q.newStop]);
      $('detail').replaceChildren(tag('b','Best net · '+q.oldBest+' → '+(q.oldBest+item.change)),
        tag('p','Before · '+series(order),'mono'),tag('p','After · '+series(s.after),'mono'),
        tag('p','Old net · '+series(item.old),'mono'),tag('p','New net · '+series(item.now),'mono'),
        tag('p',item.count+' '+(item.count===1?'order gives':'orders give')+' this result. Net rows include staying out.','small'),
        tag('p','Given the two changes alone, the universal code uses '+cap+' '+(cap===1?'symbol':'symbols')+'. This outcome has label '+item.label+', counting from zero.','small'));
    }
    for(const item of results)button('choices',show(item.change),item.change,()=>display(item));
    if(results.length)display(results[0]);
    prior=current=book;$('proof').hidden=false;
  }catch(e){message(e.message,true)}
}
for(const b of all('[data-case]'))b.onclick=()=>{
  const i=Number(b.dataset.case);
  $('list').value=[sample.stock,[0,0,1,3,3,4,4],[0,0,1,3,4,4],sample.stock][i].join(' ');
  for(const id of fields)$(id).value=sample[id];
  if(i===3)$('oldBest').value=45;
  inspect(false);
};
$('run').onclick=()=>inspect(false);$('again').onclick=()=>inspect(true);
$('save').onclick=()=>{
  if(!current)return;
  const a=tag('a');a.href=URL.createObjectURL(new Blob([JSON.stringify({...current,note:$('note').value},null,2)+'\n'],{type:'application/json'}));
  a.download='reply-log.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000);
};
$('touch').onclick=()=>{
 const box=$('reverse'),open=box.hidden;
 box.hidden=!open;$('touch').setAttribute('aria-expanded',String(open));put('touch',open?'Hide replies':'Show the three replies');
 if(!open)return;
 const data=Replies.trace([6,0,3],4,[2,1]);box.replaceChildren();
 box.append(tag('p','Start with 6, 0, 3 at a cost of 4. Exchange replies 2 and 3 first, then 1 and 2. The result is 3, 6, 0.'));
 numbers(box,'Stop',[0,1,2,3]);
 numbers(box,'Old net',data.beforeScores,i=>i===1?'peak':'');
 numbers(box,'New net',data.afterScores,i=>i===2?'peak':'');
 box.append(tag('p','The best net falls from 2 to 1. The two swaps share reply position 2.'));
};
