"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,v)=>$(id).textContent=v;
const el=(type,text='')=>{const e=document.createElement(type);e.textContent=text;return e};
const ids=['n','w','k','s','m'],alphabet='ABCDEFGHIJKLMNOPQRSTU',outcomes=['Neither','Only no','Only yes','Both'];
const input=()=>Referee.canonical({...Object.fromEntries(ids.map(id=>[id,$(id).valueAsNumber])),exact:$('exact').checked});
let current=null;
function dirty(msg='Inputs changed. Check the council again.'){
  current=null;
  $('save').hidden=$('solution').hidden=true;put('message',msg);
}
for(const id of ids)$(id).oninput=()=>dirty();
function compare(){
  if(!current)return;
  const x=Number($('left').value),y=Number($('right').value),result=Referee.comparison(current,x,y);
  all('#cells td.look').forEach(t=>t.classList.remove('look'));
  if(result){
    for(const i of [x,y])document.querySelector('#cells [data-r="'+i+'"][data-y="'+result.yes+'"]').classList.add('look');
    put('difference','No. With '+result.yes+' yes vote'+(result.yes===1?'':'s')+', the row for '+x+' gives “'+outcomes[result.left]+'” and the row for '+y+' gives “'+outcomes[result.right]+'”.');
  }else{
    put('difference',x===y?'These are the same row.':current.question.exact?
      'Yes. Both rows give the same answer under every vote count.':
      'Yes. The answers agree wherever both rows are possible. Other rows could still require a separate message.');
  }
}
function present(book){
  current=book;
  const {blind,informed,rows,question:q,clique}=book;
  $('solution').hidden=$('save').hidden=false;
  put('message',q.exact?'Recover all truth sets, including contradictions.':'Only inputs with at least one possible truth need an answer.');
  put('blind',blind);put('seen',informed);
  $('grid').hidden=!rows.length;
  if(!rows.length){
    put('reading','These budgets cannot explain so many blanks. No valid list of causes exists. The price is zero and no verdict follows.');return;
  }
  put('reading','Each number counts distinct messages. '+(blind===1?'One constant message carries no information.':blind===2?'Two messages fit in one bit.':'One bit has only two values, too few for the blind referee.'));
  const head=el('tr');
  head.append(el('th','Refusals'),el('th','Letter'));
  for(let y=0;y<=q.n-q.w;y++)head.append(el('th',y+' yes'));
  $('heads').replaceChildren(head);
  put('caption',(q.n-q.w)+' visible votes · '+q.w+' blanks');
  const body=$('cells');body.replaceChildren();
  for(const id of ['left','right'])$(id).replaceChildren();
  for(const {refusals:r,label:j,mask}of rows){
    for(const id of ['left','right'])$(id).append(new Option(r,r));
    const tr=el('tr'),letter=el('td',alphabet[j]);
    letter.className='tag';tr.append(el('th',r),letter);
    mask.forEach((t,y)=>{
      const td=el('td',t||q.exact?outcomes[t]:'—');
      td.dataset.val=t;td.dataset.r=r;td.dataset.y=y;tr.append(td);
    });
    body.append(tr);
  }
  put('legend',q.exact?'“Neither” flags a contradiction. “Both” leaves both answers possible.':'A dash marks an impossible input, outside the promise. “Both” leaves both answers possible.');
  $('right').selectedIndex=rows.length>1?1:0;
  put('proof',clique.length>1?'The refusal counts '+clique.join(', ')+' all need different letters. The displayed assignment reaches that minimum.':'There is at least one permitted row. A constant message suffices.');
  compare();
}
function run(recheck=false){
  try{
    const q=input(),book=recheck?current:Referee.table(q);
    RefAudit.inspect(q,book);
    if(recheck)put('message','Table and lower bound checked again.');
    else present(book);
  }catch(e){dirty(e.message)}
}
function preset(values){
  ids.forEach((id,i)=>$(id).value=values[i]);$('exact').checked=false;run();
}
for(const [id,v]of Object.entries({start:[5,2,3,1,1],six:[6,3,3,1,2],eight:[8,4,3,1,3],tie:[4,1,2,0,0],family:[18,6,12,6,0]}))
  $(id).onclick=()=>preset(v);
for(const id of ['yes','no'])$(id).onclick=()=>{
  $('answer').hidden=false;
  put('feedback',(id==='no'?'Right. ':'Look at the three rows. ')+'The blind referee needs three messages. If the referee sees the votes, two suffice.');
  preset([5,2,3,1,1]);
};
$('run').onclick=()=>run();$('exact').onchange=()=>run();$('again').onclick=()=>run(true);
$('left').onchange=$('right').onchange=compare;
function save(obj,name){
  const a=el('a');
  a.href=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1600);
}
$('question').onclick=()=>{try{save(input(),'referee-inputs')}catch(e){dirty(e.message)}};
$('save').onclick=()=>{
  if(!current)return;
  try{RefAudit.inspect(input(),current);save({...current,note:$('note').value},'referee-result')}
  catch(e){dirty(e.message)}
};
$('compare').onclick=()=>{
  const open=$('hidden').hidden;$('hidden').hidden=!open;
  $('compare').setAttribute('aria-expanded',String(open));put('compare',open?'Hide the comparison':'Look underneath');
};
