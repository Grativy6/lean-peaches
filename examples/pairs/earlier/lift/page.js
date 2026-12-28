"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,s)=>$(id).textContent=s,tag=(t,s,c='')=>{const b=document.createElement(t);b.textContent=s;b.className=c;return b};
const joined=xs=>xs.length?xs.join(' '):'∅';
const examples=[
  {n:12,times:[0,4,8,12,16,20],loss:1,posted:false},
  {n:3,times:[1,5],loss:1,posted:false},
  {n:3,times:[1,5,7],loss:1,posted:false}
];
function toggle(selector,attr,value){
  for(const b of all(selector))b.setAttribute('aria-pressed',String(Number(b.dataset[attr])===value));
}
function show(lost){
  const {n,times}=examples[0],fits=[];
  const patterns=times.map((_,i)=>times.filter((t,j)=>i!==j));
  const options=lost<0?patterns:[patterns[lost]];
  all('.times b').forEach((b,i)=>b.textContent=lost<0?'?':options[0][i]);
  $('car').replaceChildren();
  for(let f=0;f<n;f++){
    const valid=options.some(ts=>Floors.tape(n,ts,f).join('')==='00111');
    if(valid)fits.push(f);
    const cell=tag('span',f,valid?'yes':'');
    cell.setAttribute('aria-label','Floor '+f+(valid?' fits':' excluded'));
    $('car').append(cell);
  }
  toggle('[data-lost]','lost',lost);
  put('eligible','Possible floors · '+fits.join(', '));
  return fits.length;
}
for(const b of all('[data-count]'))b.onclick=()=>{
  const k=show(-1);toggle('[data-count]','count',Number(b.dataset.count));
  $('answer').hidden=false;
  put('outcome',(k===Number(b.dataset.count)?'Right. ':'')+'Eight floors fit with the clock missing.');
};
for(const b of all('[data-lost]'))b.onclick=()=>show(Number(b.dataset.lost));
$('reset').onclick=()=>{
  $('answer').hidden=true;toggle('[data-count]','count',-1);
  all('.times b').forEach(b=>b.textContent='?');all('[data-count]')[0].focus();
};

let step=3,flipped=false;
function stride(){
  const i=Number($('floor').value),k=4,label=i%k;
  const times=Array.from({length:12/step},(_,x)=>x*step);
  const values=Floors.tape(12,times,i);
  const total=a=>a.reduce((s,k)=>s+k,0);
  const base=total(Floors.tape(12,times,0));
  const begin=step*(total(values)-base),plain=begin+label;
  const offset=(label+k-begin%k)%k;
  if(begin+offset!==i)throw Error('Bad label recovery');
  const group=Array.from({length:step},(_,x)=>begin+x);
  toggle('[data-step]','step',step);
  put('actual',i);
  put('walk','Ticks '+joined(times)+' give readings '+joined(flipped?values.slice().reverse():values)+(flipped?' after reversal.':'.'));
  put('block','Sum '+total(values)+' minus the base sum '+base+' selects the group '+group.join(', ')+'.');
  put('tag','Passenger label '+label+' · floor modulo 4');
  put('naive',plain===i?'Direct addition works here.':'Direct addition gives floor '+plain+'.');
  put('wrap','The label is the remainder after division by 4. Count from '+begin+' until you reach a floor with label '+label+'. Move '+offset+' place'+(offset===1?'':'s')+' to reach floor '+i+'.');
  put('actualRule','This label works with both strides. Four consecutive possibilities can be tied, so three labels cannot suffice.');
  put('shuffle',flipped?'Restore order':'Reverse readings');
}
for(const b of all('[data-step]'))b.onclick=()=>{step=Number(b.dataset.step);stride()};
$('floor').oninput=stride;$('shuffle').onclick=()=>{flipped=!flipped;stride()};stride();

function question(){
  const raw=$('times').value.trim();
  const q={n:$('n').valueAsNumber,loss:$('e').valueAsNumber,posted:$('posted').checked,
    times:raw?raw.split(/\s+/).map(x=>/^\d+$/.test(x)?Number(x):NaN):[]};
  Floors.valid(q);return q;
}
let saved=null,previous=null;
function message(s,error=false){put('message',s);$('message').classList.toggle('error',error)}
function stale(){saved=null;$('result').hidden=true;message('Check this schedule before exporting.')}
for(const id of ['times','n','e','posted'])$(id).oninput=stale;
function load(i){
  const q=examples[i];$('n').value=q.n;$('e').value=q.loss;
  $('times').value=joined(q.times);$('posted').checked=q.posted;stale();
}
function solve(reuse){
  stale();
  try{
    const q=question();
    if(reuse&&!previous)throw Error('Check a schedule first.');
    const proof=reuse?previous:Floors.produce(q).receipt;
    const {edges,price,residue}=CheckLift.review(q,proof);
    const views=Floors.records(q);
    message((reuse?'Prior receipt checks. ':'')+price+' label'+(price===1?'':'s')+' needed · '+(q.posted?'timestamps shown':'timestamps hidden'));
    put('assignment','One cheapest labeling in floor order from 0 · '+joined(proof.labels)+'.');
    const largest=views[0];
    const group=[...largest.by.keys()];
    put('reason','One reading list '+joined(largest.word)+' fits '+group.length+' floor'+(group.length===1?'':'s')+' ('+group.join(', ')+'). '+
      (price>group.length?'Different lists force further pairs apart. ':'')+
      (residue>price?'Floor remainders need '+residue+' labels here.':'Floor modulo '+residue+' also works.'));
    const ex=$('examples');ex.replaceChildren();
    for(const {i,j,left,right,word}of proof.proofs){
      const a=left.map(x=>q.times[x]),b=right.map(x=>q.times[x]);
      ex.append(tag('p','Floor '+i+' at ticks '+joined(a)+' and floor '+j+' at ticks '+joined(b)+' can both show '+joined(word)+'.'));
    }
    if(!edges.some(Boolean))ex.append(tag('p','Every pair is already distinguishable.'));
    $('pairs').open=false;
    previous=saved=proof;$('result').hidden=false;
  }catch(e){message(e.message,true)}
}
for(const b of all('[data-load]'))b.onclick=()=>{load(Number(b.dataset.load));solve(false)};
$('solve').onclick=()=>solve(false);$('again').onclick=()=>solve(true);
$('save').onclick=()=>{
  if(!saved)return;
  const note={...saved,note:$('note').value};
  const blob=new Blob([JSON.stringify(note,null,2)+'\n'],{type:'application/json'});
  const a=tag('a','');a.href=URL.createObjectURL(blob);a.download='lift-receipt.json';a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),2200);
};
