"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,v)=>$(id).textContent=v;
const el=(type,text='')=>{const e=document.createElement(type);e.textContent=text;return e};
const titles={amount:'Find the correction',ledger:'Find the whole ledger',zero:'Find the location · zero announced',two:'Find the location · two announced'};
let current=null,part='amount',path=[];
function points(id){
  const raw=$(id).value.trim();
  if(!raw)return [];
  if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(raw))throw Error('Use whole sign numbers separated by commas or spaces.');
  return raw.split(/\s*,\s*|\s+/).map(Number);
}
const input=()=>Books.canonical({n:Number($('n').value),low:points('low'),high:points('high')});
function dirty(msg='The locations changed. Find new plans.'){
  current=null;$('result').hidden=$('save').hidden=true;put('message',msg);
}
for(const k of ['n','low','high'])$(k).oninput=()=>dirty();
function walk(){
  if(!current)return;
  const plan=current[part],trail=[];
  let t=plan.tree,rows=Books.worlds(current.question);
  if(part==='zero'||part==='two')rows=rows.filter(w=>w.amount===(part==='two'?2:0));
  for(const v of path){
    trail.push('Book '+t.book+' → '+v);
    rows=rows.filter(w=>w.sales[t.book]===v);
    t=v?t.one:t.zero;
  }
  put('part',titles[part]);
  put('ask',t.depth?'Open book '+t.book:part==='amount'?'The correction is '+t.answer:
     'Sign '+rows[0].sign+' needs '+rows[0].amount);
  put('remain',rows.length+' possible '+(rows.length===1?'ledger':'ledgers')+'. '+(t.depth?'At most '+t.depth+' more '+(t.depth===1?'read.':'reads.'):'This question is settled.'));
  $('back').disabled=$('reset').disabled=!path.length;
  $('read0').hidden=$('read1').hidden=!t.depth;
  put('trail',trail.join('　·　'));
  put('fixed',plan.fixed.length?'For a fixed plan open '+(plan.fixed.length===1?'book ':'books ')+plan.fixed.join(', ')+'.':'The fixed plan needs no reads.');
  const box=$('worlds');box.replaceChildren();
  for(const w of rows){
    const tr=el('tr');tr.append(el('td',w.sign),el('td',w.amount),el('td',w.sales.join(' ')));box.append(tr);
  }
}
function choose(key){
  if(!current?.[key])return;
  part=key;path=[];
  for(const b of all('[data-part]'))b.setAttribute('aria-pressed',String(b.dataset.part===key));
  walk();
}
for(const b of all('[data-part]'))b.onclick=()=>choose(b.dataset.part);
for(const z of [0,1])$('read'+z).onclick=()=>{path.push(z);walk()};
$('reset').onclick=()=>choose(part);
$('back').onclick=()=>{path.pop();walk()};
function present(book){
  current=book;
  $('result').hidden=$('save').hidden=false;
  const gaps=$('gaps');gaps.replaceChildren(el('b',book.both?'Circular gaps':'Gaps in the union'));
  for(const gap of book.gaps){
    const token=el('span',gap);token.className=gap%2?'odd':'';gaps.append(token);
  }
  const r=book.gaps.filter(x=>x%2).length;
  put('scope',book.both?'Both amounts fit at every listed sign. '+r+' odd '+(r===1?'gap':'gaps')+' in gold. The fixed price for the amount is '+r+'.':
    'The amount changes which locations are possible. The gap count alone does not price this case. The table uses the actual ledgers.');
  const check=(title,active,clear)=>title+' · '+(!active?'ruled out':clear?'every sale remains open':'at least one sale is fixed')+'.';
  put('privacy',check('Zero announced',book.zero,book.privacy[0])+' '+check('Two announced',book.two,book.privacy[1]));
  for(const b of all('[data-part]')){
    const id=b.dataset.part,z=book[id];b.disabled=!z;
    put(id+'F',z?z.fixed.length:'—');put(id+'A',z?z.tree.depth:'—');
  }
  put('message',Books.worlds(book.question).length+' possible '+(Books.worlds(book.question).length===1?'ledger':'ledgers')+' before the announcement.');
  choose('amount');
}
function run(again=false){
  try{
    const q=input(),book=again?current:Books.solve(q);GapAudit.inspect(q,book);
    if(!again)present(book);else put('message','All available plans checked, including every branch.');
  }catch(e){dirty(e.message)}
}
const cases={even:[9,'0 2 4 6 8'],three:[9,'0 1 2 4 6'],five:[9,'0 1 2 3 4'],wrap:[9,'0 1 2 5'],asym:[3,'0 2','1']};
function preset(id){
  const [n,a,b=a]=cases[id];$('n').value=n;$('low').value=a;$('high').value=b;run();
}
for(const id of Object.keys(cases))$(id).onclick=()=>preset(id);
$('run').onclick=()=>run();
$('copy').onclick=()=>{$('high').value=$('low').value;run()};
$('check').onclick=()=>run(true);
$('control').onclick=()=>{preset('asym');$('desk').scrollIntoView()};
for(const b of all('[data-guess]'))b.onclick=()=>{
  put('feedback',(b.dataset.guess==='A'?'Right! ':'Try counting gaps. ')+'Ring A costs less.');
  $('answer').hidden=false;preset('even');
};
function save(obj,name){
  const a=el('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500);
}
$('inputs').onclick=()=>{try{save(input(),'bell-inputs')}catch(e){dirty(e.message)}};
$('save').onclick=()=>{
  if(!current)return;
  try{GapAudit.inspect(input(),current);save({...current,note:$('note').value},'bell-result')}
  catch(e){dirty(e.message)}
};
