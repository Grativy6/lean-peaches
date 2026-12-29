'use strict';
const data=window.ORCHARD, rows=data.items, records=data.experiments;
const $=s=>document.getElementById(s);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const price=['All levels','Primitive','Elementary','Structural','Advanced','Research frontier'];
const room={Public:'PR 71',A:'Room A',B:'Room B',forward:'Forward'};
const n=i=>String(i).padStart(3,'0'),anchor=i=>'#'+n(i);
const a=(f,x)=>`<a href="${esc(f)}">${esc(x)}</a>`;
const fold=s=>String(s).toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'');
const tests=r=>r.tests.map(k=>records[k]), previous='../../peachedex/';
const differs=r=>tests(r).some(x=>x.status==='Differ');
const lookup=new Map(rows.map(r=>[r.id,fold([n(r.id),r.id===36?'thirty chords golden ratio':'',r.title,r.family,...r.types,r.question,r.claim,r.basket?'B'+String(r.basket).padStart(2,'0'):'',...tests(r).flatMap(t=>[t.question,t.finding,t.run])].join(' '))]));
let depth=0,selected=parseInt(location.hash.slice(1),10)||36,filtered=[],testIndex=0;
$('score').textContent=rows.filter(r=>r.tests.length).length+' / '+rows.length;
$('howmany').textContent=Object.keys(records).length+' experiments · '+rows.filter(differs).length+' with differences';
for(const f of [...new Set(rows.map(r=>r.family))].sort())$('family').add(new Option(f,f));
$('levels').innerHTML=price.map((title,i)=>`<button data-star="${i}"><small>${i?'★'.repeat(i):'Depth'}</small><b>${title}</b> <em>· ${i?rows.filter(r=>r.depth===i).length:rows.length}</em></button>`).join('');
function section(r){
 const group=tests(r),t=group[testIndex];
 if(!t)return '<div class="test"><h3>Numerical return still open</h3><p>The earlier proof sources and address comparison remain available.</p></div>';
 const choose=group.length<2?'':`<label for="test">Numerical experiment</label><select id="test" class="siblings">${group.map((q,k)=>`<option value="${k}" ${k===testIndex?'selected':''}>${k+1}. ${esc(q.question)}</option>`).join('')}</select>`;
 const lines=(t.terms||[]).map(x=>`<p><b>${esc(x.name)}</b> · ${x.role} · ${a(x.lean,'Lean '+x.line[0])} · ${a(x.rocq,'Rocq '+x.line[1])}</p>`).join('');
 return `${choose}
 <div class="test ${t.status==='Differ'?'contrary':''}">
 <div class="row"><span class="cap">${room[r.room]} &nbsp; / &nbsp; ${t.rows?t.rows.toLocaleString('en-US')+' cases':esc(t.run)}</span><span class="pill">${esc(t.status)}</span></div>
 <h3>${esc(t.question)}</h3>
 <p>${esc(t.scope)}</p>
 <details id="reveal"><summary>What happened?</summary>
 <p><b>${esc(t.finding)}</b></p><p>${esc(t.breakdown)}</p>
 <p class="limit">${esc(t.limits)}</p></details></div>
 <div class="links">${a(t.cardPath,'Editable card')}${a(t.log,t.rows?'Case table':'Recorded output')}${t.credential?a(t.credential,'Return file'):''}</div>
 ${t.rows?'<details class="play"><summary>Try a saved case</summary><div id="trial"></div></details>':''}
 <div class="methods"><section><b>${a(t.py,'Python ↗')}</b><p>${esc(t.python)}</p></section><section><b>${a(t.rs,'Rust ↗')}${t.otherRust.map(path=>' · '+a(path,path.split('/').pop())).join('')}</b><p>${esc(t.rust)}</p></section></div>
 <details class="evidence"><summary>What could both readers miss?</summary><p>${esc(t.shared)}</p><p>${esc(t.limits)}</p>
 ${t.inputFile?`<p>${a(t.inputFile,'Input conventions')} · ${a(t.anchor,'Paired statements')}</p>`:''}${lines}
 <div class="first">${t.rows?'Run from the repository root':'Original replay note'}</div><code>${esc(t.command||t.receipt)}</code>
 ${t.rows?a('checks/replay.txt','All 128 replays'):''}
 <div class="first">Result digest</div><code>${esc(t.digest)}</code>
 ${t.origins.length>1?`<p>Same experiment on ${t.origins.map(z=>a('#'+z,'#'+z)).join(' · ')}</p>`:''}
 </details>`;
}
function show(){
 const r=filtered.find(r=>r.id===selected);
 if(!r){$('focus').innerHTML='<h3>No results</h3><p>Reset the filters to search every question.</p>';return}
 let q=filtered.indexOf(r);
 const f=previous+'index.html#peach/'+r.id;
 $('focus').innerHTML=`<div class="cap">№ ${n(r.id)} &nbsp; / &nbsp; ${esc(r.family)} · ${price[r.depth]}</div>
 <h2>${esc(r.title)}</h2><p class="question">${esc(r.question)}</p>
 <div class="links">
 ${r.id===36?'<a class="lab" href="forward/chords/index.html">Rotate the twelve points ↗</a>':''}
 ${r.id===68?'<a class="lab" href="forward/strip.md">Where did 17 slots go?</a>':''}
 ${r.id===110?'<a class="lab" href="A/index.html">Explore the 44 labels ↗</a>':''}
 ${r.id===116?a('B/DISKS.md','Nine surprises'):''}
 ${r.id===142?a('B/TWO-ORDERS.md','Compare two orders'):''}
 ${a(f,'Original study')}${a(f+'/basket','Lean and Rocq')}${a(previous+'guide/'+n(r.id)+'.md','Reading notes')}</div>
 <details><summary>What did the study establish?</summary><p class="move">${esc(r.move)}</p><p>${esc(r.claim)}</p><p class="limit">${esc(r.limit)}</p>
 <p class="first">First look · ${price[r.first]} &nbsp; / &nbsp; Proof effort · ${esc(r.difficulty)}</p><p>${esc(r.why)}</p></details>
 <div id="calculation" style="margin-top:18px">${section(r)}</div>
 <div class="paging row">${q>0?a(anchor(filtered[q-1].id),'← Previous'):'<span></span>'}${a(f+'/evolution','Follow the connections')}${q+1<filtered.length?a(anchor(filtered[q+1].id),'Next →'):'<span></span>'}</div>`;
 if($('trial'))play(r,tests(r)[testIndex]);
 if($('test'))$('test').onchange=e=>{testIndex=+e.target.value;show();$('test').focus()};
 for(const el of document.querySelectorAll('#list a')){if(+el.dataset.id===selected){
   el.setAttribute('aria-current','page');const box=$('list'),frame=box.getBoundingClientRect(),line=el.getBoundingClientRect();
   if(line.top<frame.top||line.bottom>frame.bottom)box.scrollTop+=line.top-frame.top-box.clientHeight/3;
 }else el.removeAttribute('aria-current')}
}
function clear(){for(const k of ['search','family','room','status'])$(k).value='';depth=0}
function filter(){
 const q=fold($('search').value.trim()),exact=/^#?0*(\d+)$/.exec(q),key=/^b0*(\d+)$/.exec(q);
 const family=$('family').value,who=$('room').value,state=$('status').value;
 filtered=rows.filter(r=>(!depth||r.depth===depth)&&(!family||r.family===family)&&(!who||r.room===who)&&
  (!state||(state==='cases'?tests(r).some(t=>t.rows):tests(r).some(t=>t.status===state)))&&
  (!q||(exact?r.id===+exact[1]:key?r.basket===+key[1]:q.split(/\s+/).every(k=>lookup.get(r.id).includes(k)))))
 .sort((a,b)=>a.depth-b.depth||a.id-b.id);
 for(const el of document.querySelectorAll('[data-star]'))el.setAttribute('aria-pressed',+el.dataset.star===depth);
 $('list').innerHTML=filtered.map(r=>`<a href="${anchor(r.id)}" data-id="${r.id}"><b>#${n(r.id)} · ${esc(r.title)}</b><small>${'★'.repeat(r.depth)} · ${room[r.room]} · ${!r.tests.length?'Open':differs(r)?'Differ':r.tests.length===1?'1 experiment':r.tests.length+' experiments'}</small></a>`).join('');
 $('n').textContent=filtered.length+' of '+rows.length;
 if(filtered.length&&!filtered.some(x=>x.id===selected))selected=filtered[0].id;
 testIndex=0;show();
}
function refresh(){filter();if(filtered.length)try{history.replaceState(null,'',anchor(selected))}catch{}}
$('levels').onclick=e=>{let v=e.target.closest('button');if(v){depth=+v.dataset.star;refresh()}};
for(let k of ['family','room','status','search'])$(k).oninput=refresh;
$('reset').onclick=()=>{clear();refresh()};
$('surprise').onclick=()=>{if(!filtered.length){clear();filter()}let pool=filtered.filter(r=>r.id!==selected);if(!pool.length)pool=filtered;location.hash=anchor(pool[Math.floor(pool.length*Math.random())].id)};
function go(){let x=Number(location.hash.slice(1));if(!rows.some(r=>r.id===x))return;selected=x;testIndex=0;
 if(!filtered.some(r=>r.id===selected)){clear();filter()}else show();
 if(innerWidth<736)$('focus').scrollIntoView();
}
$('list').onclick=e=>{if(e.target.closest('a')?.hash===location.hash)go()};
window.onhashchange=go;filter();
if(location.hash && innerWidth<736)go();

// Text through the entire comparison keeps the largest integers exact.
async function savedCase(code,digest){
 const compressed=Uint8Array.from(atob(window.CASES[code]),c=>c.charCodeAt(0));
 const raw=await new Response(new Blob([compressed]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
 const hash=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',raw)),n=>n.toString(16).padStart(2,'0')).join('');
 if(hash!==digest)throw new Error('Different table identity');
 const s=new TextDecoder('utf-8',{fatal:true}).decode(raw);
 if(!s.endsWith('\n'))throw new Error('Incomplete rows');
 return s.slice(0,-1).split('\n');
}
function compareCase(correct,proposal){
 if(correct===proposal)return 'Exact match on this row.';
 const a=correct.split(' '),b=proposal.split(' ');
 for(let n=0;n<Math.max(a.length,b.length);n++)if(a[n]!==b[n])return `First difference at field ${n+1}. Saved ${a[n]??'(absent)'}, supplied ${b[n]??'(absent)'}.`;
 return 'Different spacing.';
}
function play(r,t){
 const root=$('trial');
 root.innerHTML='<p>Choose a row. Reveal its two-reader answer or enter a prediction. Try changing a single field.</p><button id="load">Load saved cases</button>';
 $('load').onclick=async()=>{
    let lines;
    try{lines=await savedCase(n(r.id),t.digest);if(lines.length!==t.rows)throw new Error('Wrong number of rows')}
    catch(e){root.textContent='The embedded table could not be checked in this browser. Inspect the case table and receipt above.';return}
    if(root!==$('trial'))return;
    root.innerHTML=`<label for="position" class="cap" id="counter"></label><input id="position" type="range" min="1" max="${lines.length}" step="1" value="1">
    <div class="row"><button id="middle">Control row</button><button id="last">Last row</button></div>
    <b>Input</b><code id="case"></code>
    <label for="guess">Your reply · integers separated by spaces</label>
    <textarea id="guess" rows="2"></textarea><div class="links"><button id="compare">Compare</button>
    <button id="actual">Reveal</button><button id="change">Alter one field</button></div>
    <output id="feedback" role="status"></output><p class="first">This checks an individual reply against the saved table. Run the source readers for a new computation.</p>`;
    let correct='';
    function fill(){
       let pos=+$('position').value;
       $('counter').textContent=`Case ${pos.toLocaleString('en-US')} of ${lines.length.toLocaleString('en-US')}`;
       const x=lines[pos-1].split('\t');correct=x[1];$('case').textContent=x[0];$('guess').value='';$('feedback').textContent='';
    }
    $('position').oninput=fill;
    $('last').onclick=()=>{$('position').value=lines.length;fill()};
    $('middle').onclick=()=>{$('position').value=Math.floor(lines.length/2)+1;fill()};
    $('compare').onclick=()=>{$('feedback').textContent=compareCase(correct,$('guess').value.trim())};
    $('actual').onclick=()=>{$('guess').value=correct;$('feedback').textContent='Saved answer. Change a field to test it.'};
    $('change').onclick=()=>{
       const a=correct.split(' ');a[a.length-1]=String(BigInt(a[a.length-1])+1n);
       $('guess').value=a.join(' ');$('compare').click()
    };
    fill()
 };
}
