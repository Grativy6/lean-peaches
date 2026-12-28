"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,s)=>$(id).textContent=s,alphabet='ABCDEFGH';
const list=xs=>xs.length?xs.join(', '):'None';
let current=null;
function dirty(message='Inputs changed. Check the album again.'){
  current=null;$('report').hidden=$('save').hidden=true;put('message',message);
}
function fields(q){
  const old=all('#lists input').map(i=>i.value);
  const n=$('d').valueAsNumber;
  if(!Number.isInteger(n)||n<1||n>8)return;
  $('lists').replaceChildren();
  for(const i of Photos.range(n)){
    const l=document.createElement('label'),box=document.createElement('input');
    l.textContent='Photo '+alphabet[i];box.id='p'+i;box.autocomplete='off';
    box.value=q?q.photos[i].join(' '):old[i]||'';box.oninput=()=>dirty();
    l.append(box);$('lists').append(l);
  }
}
function preset(q){
  $('m').value=q.m;$('d').value=q.photos.length;$('extra').value=q.h-1;$('s').value=q.s;fields(q);run();
}
function input(){
  const photos=all('#lists input').map(el=>{
    const s=el.value.trim();
    if(!s)return [];
    if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))throw Error('Separate whole sign numbers with spaces or commas.');
    return s.split(/\s*,\s*|\s+/).map(Number);
  });
  if(photos.length!==$('d').valueAsNumber)throw Error('Choose 1 to 8 photos.');
  return Photos.canonical({m:$('m').valueAsNumber,s:Number($('s').value),h:$('extra').valueAsNumber+1,photos});
}
function show(test=false){
  if(!current)return;
  const i=Number($('skip').value),j=Number($('stall').value),v=current.omissions[i],q=current.question;
  const row=v.rows[j];
  put('live','Possible faults without '+alphabet[i]+' · '+list(v.positions));
  put('zero',list(row.zero));put('one',list(row.one));
  put('margin','Across all stalls in this view, the smallest opposing set for the actual sign is '+
    (v.actual===null?'undefined':v.actual)+'. The smallest set supporting either value has '+v.any+'.');
  const two=row.zero.length&&row.one.length;
  $('erase').disabled=!two;$('restore').disabled=!test;
  if(!v.positions.length){put('outcome','No fault fits this partial view.');return}
  if(!two){put('outcome','This stall is already fixed without an extra clue.');return}
  if(!test){
    put('outcome','Both sales are possible. A new exclusion can settle this stall only by ruling out every sign on one side.');
    return;
  }
  const zero=row.zero.length<=row.one.length,removed=zero?row.zero:row.one;
  put(zero?'zero':'one','None');
  const meaning=current.a===null?'There is no unique full-album fault.':removed.includes(current.a)?
    'This would exclude the actual sign '+current.a+', so it is a test for the stronger promise only.':
    'This keeps the actual fault '+current.a+' possible.';
  put('outcome','Rule out '+list(removed)+' and only '+(zero?'one':'zero')+' remains. '+
    (removed.length<q.h?'This fits the exclusion limit. ':'This exceeds the exclusion limit. ')+meaning);
}
function present(book){
  current=book;
  const {question:q,all:g,a,fixed,universal,minimum}=book;
  $('report').hidden=$('save').hidden=false;
  put('message',!g.length?'No common fault. The full album contradicts the model.':a===null?'The full album still leaves '+g.length+' possible faults · '+list(g):'All photos together identify sign '+a+'.');
  put('cost','For '+q.photos.length+(q.photos.length===1?' visit':' visits')+' with up to '+(q.h-1)+(q.h===2?' extra exclusion':' extra exclusions')+', the smallest design needs '+
    minimum.signs+' signs and a budget of '+minimum.hidden+(minimum.hidden===1?' hidden sign':' hidden signs')+' per photo. This album’s widest photo hides '+Math.max(...q.photos.map(p=>p.length))+'.');
  put('actual',a===null?'No sole fault':fixed?'Pass':'Fails');
  put('any',a===null?'No sole fault':universal?'Pass':'Fails');
  $('skip').replaceChildren();$('stall').replaceChildren();
  for(const i of Photos.range(q.photos.length))$('skip').append(new Option(alphabet[i],i));
  for(const i of Photos.range(q.m+1))$('stall').append(new Option(i===q.m&&q.m%2?i+' (= 0)':String(i),i));
  const order=book.omissions.map((v,i)=>[v.any,i]).sort((a,b)=>a[0]-b[0]);
  $('skip').value=order[0][1];worst();
}
function worst(){
  if(!current)return;
  const v=current.omissions[Number($('skip').value)];
  $('stall').value=v.rows.findIndex(t=>Math.min(t.zero.length,t.one.length)===v.any);
  show();
}
function run(again=false){
  try{
    const raw=input(),book=again?current:Photos.solve(raw);
    PhotoAudit.inspect(raw,book);
    if(again)put('message','Checked every missing photo and the locations for both sales.');else present(book);
  }catch(e){dirty(e.message)}
}
for(const id of ['m','d','extra','s'])$(id).oninput=()=>{if(id==='d')fields();dirty()};
$('run').onclick=()=>run();$('again').onclick=()=>run(true);
$('build').onclick=()=>{try{preset(Photos.build($('d').valueAsNumber,$('extra').valueAsNumber+1,Number($('s').value)))}catch(e){dirty(e.message)}};
$('skip').onchange=worst;$('stall').onchange=()=>show();
$('erase').onclick=()=>show(true);$('restore').onclick=()=>show();
$('classic').onclick=()=>preset({m:7,h:1,s:0,photos:[[0,1,2,3,4],[0,1,2,5,6],[0,3,4,5,6]]});
$('nine').onclick=()=>preset(Photos.build(2,2,1));
const sample={m:11,h:2,s:0,photos:[[0,1,3,4,6],[0,7,8,9,10]]};
$('split').onclick=()=>preset(sample);
$('conflict').onclick=()=>preset({m:5,h:1,s:0,photos:[[0,1],[2,3,4]]});
$('thirteen').onclick=()=>{preset(Photos.build(3,2,0));$('desk').scrollIntoView()};
for(const id of ['yes','no'])$(id).onclick=()=>{
  $('answer').hidden=false;
  put('feedback',(id==='no'?'Right. ':'Look at the four zeroes. ')+'A true clue leaves sign 0 and at least three rivals.');
  preset(sample);
};
function save(data,name){
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1600);
}
$('question').onclick=()=>{try{save(input(),'photos-inputs')}catch(e){dirty(e.message)}};
$('save').onclick=()=>{
  if(!current)return;
  try{PhotoAudit.inspect(input(),current);save({...current,note:$('note').value},'photos-result')}
  catch(e){dirty(e.message)}
};
fields(sample);
