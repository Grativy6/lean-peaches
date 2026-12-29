'use strict';
// All data is shipped with the checkout so this works under file://.
const inventory=window.BASKETS;
const pinnedBase=kit=>'https://github.com/Grativy6/lean-peaches/blob/'+(kit.revision||inventory.revision)+'/';
const basketInfo=c=>inventory.routes[num(c.id)];
const claimSets=Object.entries(inventory.kits);
const lawRows=claimSets.flatMap(([code,kit])=>kit.rows.map(row=>({code,kit,row})));
function basketText(c){
 const b=basketInfo(c);
 return ['basket pear peach crab apples python rust rocq lean',
 ...b.kits.flatMap(p=>[p.kit,p.scope,...inventory.kits[p.kit].rows.map(r=>r.name+' '+r.key)]),
 ...b.checks.flatMap(q=>[inventory.experiments[q.record].status,inventory.experiments[q.record].question])].join(' ');
}
const localFile=(file,text)=>`<a target="_blank" rel="noopener" href="../${esc(file)}">${esc(text)}</a>`;
const pinnedLine=(kit,file,line)=>`<a class="source" target="_blank" rel="noreferrer" href="${pinnedBase(kit)}${esc(file)}#L${line}">Line ${line} ↗</a>`;
const differs=c=>basketInfo(c).checks.some(x=>inventory.experiments[x.record].status==='Differ');
function toBasket(i,row){
 return `${link(i)}/basket`+(row?'?law='+slug(row):'');
}
function currentProofs(c){
 const choices=basketInfo(c).kits;
 return choices.flatMap(p=>{
   const list=inventory.kits[p.kit].rows;
   const first=p.focus.map(n=>list.find(r=>r.name===n));
   return [...first,...list.filter(r=>!p.focus.includes(r.name))].map(r=>({p,r}));
 });
}
function basketPane(c){
 const choices=currentProofs(c), b=basketInfo(c);
 const wanted=new URLSearchParams(location.hash.split('?')[1]).get('law');
 const picked=choices.find(x=>x.r.name===wanted)||choices[0];
 const alternatives=b.checks.slice().sort((a,b)=>Number(inventory.experiments[b.record].status==='Differ')-Number(inventory.experiments[a.record].status==='Differ'));
 const items=alternatives.map((x,j)=>{
   const t=inventory.experiments[x.record],difference=t.status==='Differ';
   const files=[x.rust,...x.otherRust];
   return `<details class="sheet result" ${j===0?'open':''}><summary><span class="chip ${difference?'amber':''}">${difference?'Differ':'Match'}</span> ${esc(t.question)}</summary>
   <p><b>${esc(t.finding)}</b></p><p>${esc(t.scope)}</p><div class="programs"><div>${localFile(x.python,'Python')}<p>${esc(t.python)}</p></div>
   <div>${files.map((f,n)=>localFile(f,files.length===1?'Rust':f.split('/').pop())).join(' · ')}<p>${esc(t.rust)}</p></div></div>
   <p><b>Shared inputs</b> · ${esc(t.shared)}</p><div class="boundary">${esc(t.limits)}</div>
   <div class="flow">${localFile(x.card,'Editable card')}${x.output?localFile(x.output,'Exact cases'):''}${localFile(x.log,'Saved run')}${localFile(x.record,'JSON')}${x.related?localFile(x.record.replace('CRAB-APPLES.json','CARD.md'),'Replay instructions'):''}</div></details>`;
 }).join('');
 return `<section class="basketbox">
 <div class="upper">Inside the basket · № ${num(c.id)}</div>
 <h2>Which result did they check?</h2>
 <div class="flow"><a class="text" href="../examples/crab-apples/index.html#${num(c.id)}">${b.checks.some(x=>x.output)?'Try a saved case':'Inspect the numerical experiment'} ${icon('go')}</a>
 ${c.id===36?localFile('examples/crab-apples/forward/chords/index.html','Rotate the twelve vertices'):''}
 ${c.id===110?localFile('examples/crab-apples/A/index.html','Explore the 44 labels'):''}</div>
 <p class="introtext">Choose a declaration. Open either source locally or jump to its exact line in the published edition.</p>
 <div class="proofpick">${select('Paired result in this kit','chooseLaw',choices.map(({r,p})=>[r.name,r.name+(p.focus.includes(r.name)?' · selection':'')]),picked.r.name)}
 <a class="text" href="#baskets">Search all pairs ${icon('go')}</a></div>
 <div id="lawdetail" aria-live="polite"></div>
 <div class="numchecks"><div class="upper">Additional numerical experiments</div>
 ${items||'<p>No separate numerical experiment is linked to this entry. The two readers above check its source addresses. Follow the proof log to inspect the original mathematics.</p>'}</div></section>`;
}
function wireBasket(c){
 const selectLaw=$('#chooseLaw');
 function update(){
   const {p,r}=currentProofs(c).find(v=>v.r.name===selectLaw.value);
   const kit=inventory.kits[p.kit], leaf=r.name.split('.')[1];
   const limb=(t,file,line)=>`<div><div class="upper">${t}</div><b>${localFile(file,file.split('/').pop())}</b> ${pinnedLine(kit,file,line)}</div>`;
   const readings=lawRows.filter(x=>x.row.name.split('.')[1]===leaf);
   $('#lawdetail').innerHTML=`<div class="row proofcontext"><b>${esc(p.tag)} · ${esc(p.kit)}</b>${localFile(kit.folder+'/README.md','Study notes')}</div>
   <p>${esc(p.scope)}</p>
   <div class="limbs">${limb('🍑 Lean',r.lean,r.left)}${limb('🍐 Rocq',r.rocq,r.right)}
   ${limb(r.mode==='body'?'Shared expression':'Paired by name',kit.terms,r.at)}</div>
   <div class="flow small kitlogs">${kit.logs.map((v,j)=>localFile(v,'Proof log'+(kit.logs.length>1?' '+(j+1):''))).join(' · ')}</div>
   <article class="namebox">
   <div class="upper">🦀🍎 &nbsp; Python + Rust · Name check</div>
   <h3>What if only <code>${esc(leaf)}</code> arrived?</h3>
   <button class="outline" id="unmask" aria-expanded="false" aria-controls="price">Hide the module</button>
   <div id="price" hidden><p>${r.count===1?'Just one declaration has that name in this edition. It needs no extra bits.':`<b>${r.count} declarations</b> share that name. A fixed-width label needs <b>${r.bits} ${r.bits===1?'bit':'bits'}</b> to tell them apart. ${2**(r.bits-1)} labels fall short. ${2**r.bits} suffice.`}</p>
   <div class="same-name">${readings.map(({kit,row})=>`<a href="${toBasket(row.name===r.name?c.id:kit.ids[0],row.name)}">${esc(row.name)}</a>`).join('')}</div></div>
   <p class="fine">These readers check addresses and shared wording where present. They cannot decide whether two definitions mean the same thing.</p>
   <div class="flow">${localFile('examples/pairs/check.py','Python')}${localFile('examples/pairs/reader.rs','Rust')}${localFile('examples/pairs/checks.txt','Results')}${localFile('examples/pairs/README.md','Repeat the check')}</div></article>`;
   $('#unmask').onclick=()=>{const p=$('#price');p.hidden=!p.hidden;$('#unmask').setAttribute('aria-expanded',String(!p.hidden));$('#unmask').textContent=p.hidden?'Hide the module':'Restore the module'};
 }
 selectLaw.onchange=()=>{update();try{history.replaceState(null,'',toBasket(c.id,selectLaw.value))}catch{}};
 update();
}
function lawShelf(args){
 M.innerHTML=header('The proof shelf','Find a basket','Start with a name or a number. Each row opens both declarations and the test of what the name alone can tell you.')+
 `<section class="shell block"><div class="flow examples"><a href="#baskets?q=price_law">Try price_law</a><a href="#baskets?q=%23001">#001 · Two trails</a><a href="#baskets?q=B108">B108 · Hide the radius</a><a href="#collection?evidence=differ">Two disagreements</a></div>
 <form class="lookup" role="search"><label for="lname" class="upper">Name, kit or study</label><div class="search">${icon('search')}<input type="search" id="lname" value="${esc(args.get('q')||'')}" placeholder="e.g. exact_law, B80, #151 or clearance"></div></form>
 <div class="row"><strong id="howmany" role="status"></strong><div class="flow"><button class="text" id="lawprev">← Previous</button><button class="text" id="lawnext">Next →</button></div></div>
 <div id="lawlist"></div><a href="guide/BASKETS.md">Plain index</a> · <a href="../examples/pairs/MAP.md">Scope and checks</a></section>`;
 let start=0, matches=[], size=25;
 function paint(){
   $('#howmany').textContent=matches.length?`${start+1}–${Math.min(start+size,matches.length)} of ${matches.length.toLocaleString('en-US')} pairs`:'No matches. Try a shorter name.';
   $('#lawprev').disabled=start===0;$('#lawnext').disabled=start+size>=matches.length;
   $('#lawlist').innerHTML=matches.slice(start,start+size).map(({code,row,kit})=>{
    const ids=kit.ids.map(id=>`<a href="${toBasket(id,row.name)}">#${num(id)} · ${esc(byID.get(id).title)}</a>`).join(' &nbsp; ');
    return `<article><div><b>${esc(row.name)}</b><small>${esc(code)} · ${row.mode==='name'?'Paired names':'Shared expression'}</small></div><div>${ids}</div><span>${row.count} × ${esc(row.name.split('.')[1])}</span></article>`;
   }).join('');
 }
 function refresh(){
    const query=fold($('#lname').value), test=/^#0*(\d+)$/.exec(query);
    const exact=lawRows.filter(({row})=>fold(row.name.split('.')[1])===query||fold(row.name)===query);
    matches=exact.length?exact:lawRows.filter(({code,kit,row})=>test?kit.ids.includes(+test[1]):
     /^b\d+$/i.test(query)?kit.ids.some(i=>byID.get(i).basket===+query.slice(1)):
     fold([code,row.name,row.key,...kit.ids.map(i=>byID.get(i).title)].join(' ')).includes(query));
    start=0;paint();
    try{history.replaceState(null,'','#baskets'+(query?'?q='+slug(query):''))}catch{}
 }
 $('#lname').oninput=refresh;$('.lookup').onsubmit=e=>e.preventDefault();
 $('#lawprev').onclick=()=>{start-=size;paint()};$('#lawnext').onclick=()=>{start+=size;paint()};refresh();
}
