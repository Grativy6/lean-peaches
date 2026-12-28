"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,v)=>$(id).textContent=v;
const el=(type,text='')=>{const e=document.createElement(type);e.textContent=text;return e};
function show(which){
  const body=$('book').tBodies[0];
  body.replaceChildren();
  for(const item of Fair.story()){
    if((which&1)&&item.left||(which&2)&&item.right)continue;
    const row=el('tr');
    item.row.forEach(x=>row.append(el('td',x)));body.append(row);
  }
  for(const b of all('[data-mode]'))b.setAttribute('aria-pressed',String(Number(b.dataset.mode)===which));
  put('howMany',['Five ledgers','Three ledgers','Three ledgers','One ledger'][which]);
  put('why',['Every starting sale from 0 through 4 works.','A + C falls short of six. A sold at most two pies.','B + D falls short of six. B sold at most two pies, so A sold at least two.','A sold at most two and at least two. Both promises held separately. Together the papers tell Jo every sale.'][which]);
}
for(const b of all('[data-mode]'))b.onclick=()=>show(Number(b.dataset.mode));
for(const id of ['yes','no'])$(id).onclick=()=>{
  $('answer').hidden=false;
  put('feedback',id==='yes'?'Yes. Jo can identify all six sales.':'Compare the two lists. Only one ledger appears on both.');
  show(3);
};
const readList=(id,empty=false)=>{
  const s=$(id).value.trim();
  if(!s&&empty)return [];
  if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))throw Error('Separate whole numbers with spaces or commas.');
  return s.split(/\s*,\s*|\s+/).map(Number);
};
const input=(max=false)=>Fair.canonical({
  signs:readList('signs'),k:$('k').valueAsNumber,q:$('q').valueAsNumber,cuts:max?[]:readList('cuts',true)
});
let current=null;
function dirty(message='Inputs changed. Price the cuts again.'){
  current=null;$('save').hidden=$('solution').hidden=$('view').hidden=true;
  put('message',message);
}
['signs','k','q','cuts'].forEach(id=>$(id).oninput=()=>dirty());
function selectRank(rank,ledgers){
  all('#groups button').forEach(b=>b.setAttribute('aria-pressed',String(Number(b.textContent)===rank)));
  put('chosen','Rank '+rank+'　·　'+ledgers[rank].map((v,i)=>String.fromCharCode(65+i)+' = '+v).join('　'));
}
function draw(book){
  const root=$('groups'),ledgers=Fair.books(book.question.signs);root.replaceChildren();
  for(const [a,b]of book.classes){
    const cell=el('div');
    if(a===b)cell.className='single';
    for(let i=a;i<=b;i++){
      const button=el('button',i);
      button.setAttribute('aria-label','Rank '+i+(a===b?', isolated':', grouped with '+(b-a)+' others'));
      button.onclick=()=>selectRank(i,ledgers);cell.append(button);
    }
    root.append(cell);
  }
  selectRank(book.classes.find(([i,j])=>i===j)?.[0]??0,ledgers);
}
const list=v=>v.join(', ')||'none';
function run(mode='new'){
  try{
    const raw=input(mode==='best');
    if(mode==='best'){
      raw.cuts=Fair.maximum(Fair.books(raw.signs).length,raw.k,raw.q);
      $('cuts').value=raw.cuts.join(' ');
    }
    const book=mode==='check'?current:Fair.plan(raw);
    const report=PaperAudit.review(raw,book);
    const {price,window:w,assignment,stop,maxCuts,sales}=book;
    const plans=$('plans');plans.replaceChildren();
    put('message',(report.reachable?price+' '+(price===1?'paper':'papers'):'Impossible cut at '+stop)+(mode==='check'?' · checked':''));
    let explain;
    if(!report.reachable)explain='A cut here would leave fewer than '+raw.k+' rows at one edge. Adding papers cannot fix that.';
    else if(price===0)explain='The signs alone already leave the requested group. No further report is needed.';
    else{
      explain=(report.withinBudget?'Within budget. ':'Over budget. ')+
        (raw.k===1?'Every cut can go in one paper.':
        'Ranks '+w[0]+' to '+(w[0]+raw.k-1)+' include '+price+' requested '+(price===1?'change':'changes')+' ('+list(w)+'). Each paper can make only one of them.');
      for(const [i,cuts]of assignment.entries()){
        const p=el('p');
        p.append(el('b','Paper '+(i+1)+' · cut before '+list(cuts)));
        p.append('Group sizes '+Fair.spans(sales.length,cuts).map(([a,b])=>b-a+1).join(' + '));
        plans.append(p);
      }
    }
    put('cost',explain);
    put('budget',sales.length+' possible '+(sales.length===1?'ledger':'ledgers')+'. Your budget can distinguish at most '+(maxCuts.length+1)+' '+(maxCuts.length?'groups':'group')+'.');
    $('view').hidden=!report.reachable;
    if(report.reachable)draw(book);
    current=book;$('solution').hidden=$('save').hidden=false;
  }catch(e){dirty(e.message)}
}
$('again').onclick=()=>run('check');$('best').onclick=()=>run('best');$('run').onclick=()=>run();
for(const [id,cuts] of [['close','3 4 5'],['loose','3 4 6'],['fair','2 3']])$(id).onclick=()=>{
  $('signs').value=Array(6).fill(id==='fair'?4:9).join(' ');
  $('cuts').value=cuts;$('k').value=id==='fair'?'2':'3';$('q').value='2';run();
};
function save(data,name){
  const a=el('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500);
}
$('question').onclick=()=>{try{save(input(),'fair-inputs')}catch(e){dirty(e.message)}};
$('save').onclick=()=>{
  if(!current)return;
  try{PaperAudit.review(input(),current);save({...current,note:$('note').value},'fair-result')}
  catch(e){dirty(e.message)}
};
$('show').onclick=()=>{
  const open=$('limitsText').hidden;$('limitsText').hidden=!open;
  $('show').setAttribute('aria-expanded',String(open));put('show',open?'Hide both reports':'Read both reports');
};
