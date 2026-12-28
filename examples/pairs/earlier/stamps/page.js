"use strict";
const $=id=>document.getElementById(id);
const put=(id,v)=>$(id).textContent=v;
const nodes=s=>[...document.querySelectorAll(s)];
const el=(kind,s,c='')=>{const e=document.createElement(kind);e.textContent=s;e.className=c;return e};
const sample='E PPPEEE P';
const modes={free:'Free order',blocks:'Blocks',strict:'Strict clock'};
function display(parent,q,receipt,preferred){
  const v=ClockCheck.review(q,receipt);
  const n=q.p.length;
  const box=$(parent),buttons=el('div','','buttons'),line=el('div','','chain');
  const ticket=el('div','','ticket');ticket.setAttribute('aria-live','polite');
  line.append(el('span','Possible counts'),buttons);
  box.replaceChildren(line,ticket);
  function choose(k){
    const index=v.counts.indexOf(k),w=receipt.witnesses[index],wins=v.winning[index];
    if(!w)throw Error('Missing order.');
    for(const b of buttons.children)b.setAttribute('aria-pressed',String(Number(b.textContent)===k));
    ticket.replaceChildren(el('b',modes[q.mode]+' · '+k+' of '+n+' penalties first'));
    let i=0,j=0,seen=-1,run;
    const row=el('div','','row');
    for(const kind of w.order){
      const pen=kind==='P',time=pen?q.p[i++]:q.e[j++];
      if(time!==seen){
        const group=el('div','','group');
        run=el('div','','run');
        group.append(el('small',parent==='trial'?'09:0'+time:'Time '+(time+1)),run);
        row.append(group);seen=time;
      }
      run.append(el('i',kind+(pen?i:j),pen?'p':''));
    }
    if(n===0){ticket.append(el('p','No events and no pairings are required.'));return}
    const links=el('div','','links');
    for(let k=0;k<n;k++){
      const lead=wins.includes(k);
      const label=el('span','P'+(k+1)+' ↔ E'+(w.link[k]+1)+(lead?' · first':''),lead?'active':'');
      links.append(label);
    }
    ticket.append(row,el('p',q.link===null?'One possible set of links':'Your fixed links'),links);
    if(q.mode==='strict')ticket.append(el('p','Equal minutes do not count. The order within each minute just illustrates that decision.','small'));
    else if(q.link!==null){
      const ties=q.p.filter((t,i)=>q.e[q.link[i]]===t).length;
      ticket.append(el('p',ties+' linked pairs share their timestamp. '+(q.mode==='free'?'Each adds one to the interval width.':'Each minute has to move its tied pairs together.'),'small'));
    }
  }
  for(let k=0;k<=n;k++){
    const b=el('button',k,'soft');
    b.disabled=!v.counts.includes(k);
    b.title=b.disabled?'No matching order':'Inspect a witness for '+k;
    b.onclick=()=>choose(k);buttons.append(b);
  }
  const selected=v.counts.includes(preferred)?preferred:v.counts[0];
  choose(selected);
  return v;
}
function mark(sel,attr,val){for(const b of nodes(sel))b.setAttribute('aria-pressed',String(b.dataset[attr]===val))}
function trial(mode){
  const q=Orders.parse(sample,'',mode);
  display('trial',q,Orders.solve(q),1);
  mark('[data-rule]','rule',mode);
}
for(const b of nodes('[data-guess]'))b.onclick=()=>{
  mark('[data-guess]','guess',b.dataset.guess);
  $('answer').hidden=false;
  put('verdict',(b.dataset.guess==='free'?'Right. ':'')+'Only free interleaving permits one.');
  put('why','Free order gives 0, 1, 2 or 3. Blocks give 0, 2 or 3. The endpoints agree. Select a count to see a witness. A crossed-out count is impossible under this rule.');
  trial('free');
};
for(const b of nodes('[data-rule]'))b.onclick=()=>trial(b.dataset.rule);
$('reset').onclick=()=>{$('answer').hidden=true;mark('[data-guess]','guess','');nodes('[data-guess]')[0].focus()};
const cases=[[sample,'','free'],['E P E P E P E P E P','','free'],['PPEE','','blocks'],[sample,'4 1 2 3','free']];
let previous=null,current=null;
function message(s,bad=false){put('message',s);$('message').classList.toggle('error',bad)}
function stale(){current=null;$('proof').hidden=true;message('Inspect the current log before saving.')}
function inspect(again=false){
  stale();
  try{
    const q=Orders.parse($('log').value,$('fixed').value,$('mode').value);
    if(again&&!previous)throw Error('Inspect a log first.');
    const answer=again?previous:Orders.solve(q);
    const v=display('detail',q,answer,1);
    previous=current=answer;$('proof').hidden=false;
    message((again?'Prior receipt checks. ':'')+'Verified counts · '+v.counts.join(', '));
  }catch(e){message(e.message,true)}
}
for(const b of nodes('[data-case]'))b.onclick=()=>{
  const [log,link,mode]=cases[Number(b.dataset.case)];
  $('log').value=log;$('fixed').value=link;$('mode').value=mode;
  inspect();
};
for(const id of ['log','fixed','mode'])$(id).oninput=stale;
$('run').onclick=()=>inspect();
$('prior').onclick=()=>inspect(true);
$('save').onclick=()=>{
  if(!current)return;
  const note={...current,note:$('note').value};
  const a=el('a','');
  a.href=URL.createObjectURL(new Blob([JSON.stringify(note,null,2)+'\n'],{type:'application/json'}));
  a.download='timestamps.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000);
};
