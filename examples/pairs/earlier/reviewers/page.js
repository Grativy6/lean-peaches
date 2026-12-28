"use strict";
const $=id=>document.getElementById(id),all=s=>[...document.querySelectorAll(s)];
const put=(id,x)=>$(id).textContent=x;
const el=(tag,text='')=>{const node=document.createElement(tag);node.textContent=text;return node};
const pair=p=>p.toString(2).padStart(2,'0');
let q={rules:'001',menu:1},current=null;
const edge=i=>Pairs.alphabet[i]+Pairs.alphabet[(i+1)%q.rules.length];
const optional=(i,x)=>2*x+(x^1^Number(q.rules[i]));
function dirty(){
  current=null;
  $('solution').hidden=$('save').hidden=true;
  put('message','Check the new set of permissions.');
}
function updateLine(line,i){
  const g=Number(q.rules[i]);
  line.querySelector('code').textContent='Keep '+(g?'01, 10':'00, 11');
  for(const x of [0,1]){
    const active=Boolean(q.menu>>(2*i+x)&1);
    const b=line.querySelector('[data-x="'+x+'"]');
    b.textContent=(active?'✓ ':'+ ')+pair(optional(i,x));
    b.setAttribute('aria-pressed',String(active));
    b.setAttribute('aria-label',edge(i)+' extra '+pair(optional(i,x)));
  }
}
function render(){
  $('n').value=q.rules.length;
  $('editor').replaceChildren();
  for(const i of Pairs.range(q.rules.length)){
    const line=el('div');line.className='row';
    const select=el('select');select.setAttribute('aria-label',edge(i)+' rule');
    select.append(new Option('Same','0'),new Option('Different','1'));select.value=q.rules[i];
    select.onchange=()=>{
      q.rules=q.rules.slice(0,i)+select.value+q.rules.slice(i+1);
      q.menu&=~(3<<(2*i));dirty();updateLine(line,i);
    };
    line.append(el('b',edge(i)),select,el('code'));
    for(const x of [0,1]){
      const button=el('button');button.className='extra';button.dataset.x=x;
      button.onclick=()=>{q.menu^=1<<(2*i+x);dirty();updateLine(line,i)};
      line.append(button);
    }
    updateLine(line,i);$('editor').append(line);
  }
}
function list(mask){
  return Pairs.range(2*q.rules.length).filter(j=>mask>>j&1).map(j=>edge(j>>1)+' '+pair(optional(j>>1,j%2))).join(', ')||'none';
}
function table(minimum){
  if(!current)return;
  const chosen=minimum?current.options[Number($('plans').value)]:q.menu;
  const data=minimum?Pairs.outputs({...q,menu:chosen}):current.all;
  for(const id of ['whole','least'])$(id).setAttribute('aria-pressed',String((id==='least')===minimum));
  put('scope',(minimum?'Minimum additions · ':'Selected additions · ')+list(chosen)+'. A tick means a draw exists. A cross marks a missing witness.');
  const area=$('pairs');area.replaceChildren();
  const words=$('words');words.textContent=data.rows.join('  ')||'No complete draw.';
  put('howMany','All complete draws ('+data.rows.length+')');
  let show=null;
  data.supported.forEach((line,i)=>{
    const row=el('div');row.className='row';row.append(el('b',edge(i)));
    line.forEach((w,p)=>{
      if(w===null){row.append(el('span','·'));return}
      const button=el('button',pair(p)+(w?' ✓':' ×'));
      button.className=w?'fits':'absent';
      button.setAttribute('aria-label',edge(i)+' '+pair(p)+(w?' has a witness':' has no witness'));
      button.onclick=()=>{
        for(const other of all('#pairs button'))other.setAttribute('aria-pressed',String(other===button));
        put('detail',edge(i)+' '+pair(p)+(w?' occurs in '+w+'. Read the bits in seat order starting at A.':' has no complete draw. Follow the remaining links back to the start.'));
      };
      if(!show||(!w&&show.className!=='absent'))show=button;
      row.append(button);
    });
    area.append(row);
  });
  show.click();
}
function run(recheck=false){
  try{
    const book=recheck?current:Pairs.solve(q);
    const result=PairAudit.inspect(q,book);
    if(recheck){put('message','Checked the return paths, exact draw count and minimum repairs again.');return}
    current=book;
    $('solution').hidden=$('save').hidden=false;
    put('message','All optional additions shown with ticks are included in the first two counts.');
    put('drawCount',result.count);put('lost',result.missing);
    put('cost',result.price===null?'None':result.price);
    put('finding',result.price===null?'No subset of the selected additions can support every pair. Try allowing more choices.':
      result.price===0?'The original rules already work. An extra pair can still lack a witness.':
      result.ways===1?'There is one smallest repair.':'There are '+result.ways+' different smallest repairs.');
    $('plans').replaceChildren();
    book.options.forEach((_,i)=>$('plans').append(new Option((i+1)+' of '+book.options.length,i)));
    $('least').hidden=$('choice').hidden=!book.options.length;
    table(false);
  }catch(e){dirty();put('message',e.message)}
}
function preset(rules,menu){q={rules,menu};render();run()}
$('one').onclick=()=>preset('001',1);
$('three').onclick=()=>preset('001',25);
$('four').onclick=()=>preset('001',15);
$('even').onclick=()=>preset('000',1);
$('n').onchange=()=>{q={rules:'0'.repeat(Number($('n').value)-1)+'1',menu:0};render();dirty()};
$('all').onclick=()=>preset(q.rules,4**q.rules.length-1);
$('clear').onclick=()=>preset(q.rules,0);
$('run').onclick=()=>run();$('again').onclick=()=>run(true);
$('least').onclick=$('plans').onchange=()=>table(true);$('whole').onclick=()=>table(false);
for(const id of ['yes','no'])$(id).onclick=()=>{
  $('answer').hidden=false;
  put('feedback',(id==='no'?'Right. ':'Check the other pairs. ')+'One successful draw leaves four permissions unused.');
  preset('001',1);
};
for(const id of ['right','offer'])$(id).onchange=()=>put('reply','Inputs changed. Check the link again.');
$('join').onclick=()=>{
  const r=Number($('right').value),d=Number($('offer').value);
  const out=Pairs.fuse([1,2,0],0,17,1,r,1,2,d,1);
  put('reply','Both local steps pass. The right record packs to '+out.raw+'. '+
    (out.accepted?'The draw and the proposed B match.':
      r!==17?'The two B records have different draw numbers.':'The two records match, but the offered occurrence is different.'));
};
function save(obj,name){
  const a=el('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)+'\n'],{type:'application/json'}));
  a.download=name+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500);
}
$('question').onclick=()=>save(Pairs.canonical(q),'pairs-inputs');
$('save').onclick=()=>{
  if(!current)return;
  try{PairAudit.inspect(q,current);save({...current,note:$('note').value},'pairs-result')}
  catch(e){dirty();put('message',e.message)}
};
render();
