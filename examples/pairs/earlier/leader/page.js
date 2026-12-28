"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,v)=>$(id).textContent=v,abc=Labels.abc;
const el=(type,text='')=>{const e=document.createElement(type);e.textContent=text;return e};
const words=xs=>xs.map(x=>abc[x]).join(', ');
let current=null;
for(const b of all('[data-guess]'))b.onclick=()=>{
  $('answer').hidden=false;
  put('feedback',(b.dataset.guess==='B'?'Yes! ':'Compare AB with BD. ')+'B is the only name on both slips.');
};
const inputs=()=>['n','r','k'].map(id=>$(id).valueAsNumber);
function settings(){
  const [n,r,k]=inputs();
  return Labels.canonical({n,r,k,vote:$('vote').value.trim(),review:$('review').value.trim()});
}
function dirty(msg='Inputs changed. Check both desks again.'){
  current=null;
  $('save').hidden=$('solution').hidden=$('mix').hidden=true;put('message',msg);
}
for(const id of ['n','r','k','vote','review'])$(id).oninput=()=>dirty();
function read(x,y){
  if(!current)return;
  $('left').value=x;$('right').value=y;
  const z=Labels.join(current,x,y),box=$('joined'),q=current.question;
  box.replaceChildren();
  box.append(el('p','Vote label '+q.vote[x]+' includes '+words(current.table[x].x)+'.'),
             el('p','Review label '+q.review[y]+' includes '+words(current.table[y].y)+'.'));
  box.append(el('strong',!z.length?'No common leader':z.length>1?'Several matches · '+words(z):'Only '+words(z)+' matches.'));
  if(x!==y)box.append(el('p',z.length===1&&!z.includes(x)&&!z.includes(y)?
    'A third name. Neither source was '+abc[z[0]]+'.':'The sources differ. No single-draw conclusion follows.'));
  else box.append(el('p','The two slips here use the same source name. Check the draw separately.'));
}
for(const id of ['left','right'])$(id).onchange=()=>read(Number($('left').value),Number($('right').value));
function present(book,result){
  const {question:q,cross,conflict,minimum:[a,b]}=book;
  const ok=result.vote&&result.seating;
  put('message',ok?'Both desk rules hold':result.vote?'Seating check fails':result.seating?'Vote rule fails':'Both rules fail');
  put('price','Minimum labels · '+a+' for the vote, '+b+' per reviewer. This plan uses '+new Set(q.vote).size+' and '+new Set(q.review).size+'.');
  if(conflict){
    const {i,j,board}=conflict;
    put('officer','Vote · The same replies '+board+' fit a true yes led by '+abc[i]+' or a true no led by '+abc[j]+'. A dash means blank.');
  }else put('officer','Vote · The label and named votes settle the truth. The smallest label group alone has '+Math.min(...book.table.map(r=>r.x.length))+' possible '+(Math.min(...book.table.map(r=>r.x.length))===1?'leader.':'leaders.'));
  if(cross)put('seating','Review · Leader '+abc[cross.leader]+' with followers '+words(cross.followers)+' is a legal mismatch. Their predecessor '+abc[cross.prior]+' shares that leader label.');
  else put('seating','Review · Matching labels can certify the seating, given no repeated name.');
  put('exposure',book.unused+' unused label '+(book.unused===1?'pair. ':'pairs. ')+result.targets.length+' of '+q.n+' names can be imitated by mixing different sources.');
  for(const id of ['left','right']){
    $(id).replaceChildren();
    for(const i of Labels.seq(q.n))$(id).append(new Option(abc[i],String(i)));
  }
  const buttons=$('targets');buttons.replaceChildren();
  for(const i of result.targets){
    const button=el('button','Imitate '+abc[i]);button.className='soft';
    button.onclick=()=>read(...book.table[i].splice);buttons.append(button);
  }
  read(0,0);
}
function run(again=false){
  try{
    const q=settings(),book=again?current:Labels.assess(q);
    const result=LabelAudit.inspect(q,book);
    current=book;
    if(!again)present(book,result);
    else put('message','Table checked again');
    $('save').hidden=$('solution').hidden=$('mix').hidden=false;
  }catch(e){dirty(e.message)}
}
function preset(n,r,k){
  try{
    const q=Labels.example(n,r,k);
    for(const id of Object.keys(q))$(id).value=q[id];
    run();
  }catch(e){dirty(e.message)}
}
$('four').onclick=()=>preset(4,3,1);
$('five').onclick=()=>preset(5,3,1);
$('seven').onclick=()=>preset(7,5,1);
$('swap').onclick=()=>{
  [$('vote').value,$('review').value]=[$('review').value,$('vote').value];
  run();
};
$('make').onclick=()=>preset(...inputs());
$('run').onclick=()=>run();
$('again').onclick=()=>run(true);
function save(obj,name){
 const a=el('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)+'\n'],{type:'application/json'}));
 a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1600);
}
$('question').onclick=()=>{try{save(settings(),'labels-inputs')}catch(e){dirty(e.message)}};
$('save').onclick=()=>{
  if(!current)return;
  try{LabelAudit.inspect(settings(),current);save({...current,note:$('note').value},'labels-result')}
  catch(e){dirty(e.message)}
};
