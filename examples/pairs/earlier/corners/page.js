"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,text)=>$(id).textContent=text;
function paint(keys,name,m){
  for(const el of keys){
    const i=Number(el.dataset[name]),set=!!(m&(1<<i));
    el.setAttribute('aria-pressed',String(set));
    el.textContent=set?'✓ In':'Out';
  }
}
let g=14,m=255,current=null;
const gates=all('[data-g]'),keys=all('[data-w]');
function describe(){
  paint(gates,'g',g);
  $('answer').hidden=false;
  if(!g){put('answer','Nothing fits. This is inconsistent evidence, so there is no verdict.');return}
  const z=Corners.opening(g);
  const hint=z.count>2?'The hardest branch still needs both questions.':
    z.count===1?'Both answers are fixed.':
    z.work&&z.effect?'Both answers are open, but either test settles both.':
    z.work?'Only ability is open. Ask for a repair test.':'Only the vote effect is open. Ask for the control.';
  put('answer',z.count+' possible '+(z.count===1?'pair':'pairs')+' · '+z.price+' '+(z.price===1?'question':'questions')+'. '+hint);
}
for(const el of gates)el.onclick=()=>{g^=1<<Number(el.dataset.g);describe()};
$('diag').onclick=()=>{g=9;describe()};
$('reset').onclick=()=>{g=14;describe()};
for(const el of all('[data-guess]'))el.onclick=()=>{
  g=14;describe();
  put('decision',(el.dataset.guess==='no'?'Right. ':'Try counting possible replies. ')+
    'One yes or no can separate two possibilities. Removing one pair still leaves three. Try removing a second.');
};
const input=()=>({permissions:m,falseFailures:Number($('a').value),falsePasses:Number($('b').value)});
function changed(){
  current=null;$('proof').hidden=$('save').hidden=true;
  paint(keys,'w',m);put('message','Inputs changed. Find the cost again.');
}
for(const el of keys){
  const i=Number(el.dataset.w);
  el.setAttribute('aria-label',['Neither job','Cut only','Weld only'][i>>1]+', '+(i%2?'pitch won':'no vote change'));
  el.onclick=()=>{m^=1<<i;changed()};
}
paint(keys,'w',m);
for(const id of ['a','b'])$(id).onchange=changed;
function run(again=false){
  try{
    const data=again?current:Corners.inspect(input());
    const result=Corners.review(input(),data);
    put('message',result.price+' questions'+(again?' · checked again':''));
    put('which',(data.profiles===15?'All four answer pairs':'Three answer pairs')+' remain possible. Ask the matched control first.');
    const box=$('instructions');box.replaceChildren();
    for(const c of data.columns){
      const p=document.createElement('p'),label=document.createElement('b');
      label.textContent=(c.effect?'Pitch won':'No change')+' · '+c.count+' further '+(c.count===1?'test':'tests');
      p.append(label,c.rivals.length?c.plans.map(([x,y])=>[x?x+' cut':'',y?y+' weld':''].filter(Boolean).join(' and ')+' pass'+(x+y===1?'':'es')).join(' or ')+'.':'Only the fully able worker survives.');
      box.append(p);
    }
    current=data;$('proof').hidden=$('save').hidden=false;
  }catch(e){changed();put('message',e.message)}
}
$('run').onclick=()=>run();$('again').onclick=()=>run(true);
for(const [id,mask]of [['free',255],['point',219]])$(id).onclick=()=>{
  m=mask;$('a').value=$('b').value='0';changed();run();
};
$('noise').onclick=()=>{$('a').value=$('b').value='1';changed();run()};
function save(data,name){
  const a=document.createElement('a');
  a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500);
}
$('question').onclick=()=>{
  try{save(Corners.canonical(input()),'two-jobs')}catch(e){changed();put('message',e.message)}
};
$('save').onclick=()=>{
  if(!current)return;
  try{Corners.review(input(),current);save({...current,note:$('note').value},'two-jobs-result')}
  catch(e){changed();put('message',e.message)}
};
