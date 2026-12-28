function probe(steps,from,to){
 const seen=new Map([[to,[to]]]);
 for(const [x,path] of seen)for(const [a,b]of steps)if(a===x&&!seen.has(b))seen.set(b,[...path,b]);
 if(steps.some(([a,b])=>a===from&&b===to))return {type:'Present',reason:'This plan already includes the proposed arrow.'};
 if(seen.has(from))return {type:'Blocked',path:seen.get(from)};
 return {type:'Clear',cut:[...seen.keys()].sort((a,b)=>a-b)};
}
function testArrow(from,to,modes){
 const proofPairs=links.filter(e=>e.kind==='proof').map(e=>[e.from,e.to]);
 const plans=modes.includes('proof')?[{name:'Recorded proof use between studies',steps:proofPairs}]:data.scopes.filter((s,j)=>modes.includes(String(j)));
 let records=plans.map(s=>({scope:s.name,...probe(s.steps,from,to)})),v=new Set(records.map(r=>r.type));
 let verdict=!v.size?'No verdict':v.size===1?[...v][0]:v.has('Present')?'No verdict':'Mixed';
 return {edition:data.edition,proposed:[from,to],verdict,records};
}
function gate(q){
 const from=byID.has(+q.get('from'))?+q.get('from'):151,to=byID.has(+q.get('to'))?+q.get('to'):25;
 const modes=(q.get('plans')??'0,1').split(',');
 const proofMode=modes.includes('proof');
 const r=testArrow(from,to,modes);
 const verdict={Clear:'The arrow fits the chosen scope. It still needs a reason.',Blocked:'The proposed link would close a cycle in every selected graph.',Mixed:'A path in one plan and a separating set in another give opposite answers.',Present:'Already recorded. The missing-arrow test does not apply.','No verdict':r.records.length?'A selected graph already has that link. Try a scope where it is absent everywhere.':'Choose at least one history before drawing a conclusion.'};
 M.innerHTML=header('Free to Open · #151','Would this arrow fit?','Propose a strict order. The test leaves the catalog unchanged. A clear arrow earns permission to investigate, never credit for having happened.')+`
 <section class="shell block"><div class="flow tabs"><a class="${!proofMode?'chosen':''}" href="#gate?from=151&to=25">Two lesson plans</a><a class="${proofMode?'chosen':''}" href="#gate?plans=proof&from=88&to=79">Measured page graph</a></div>
 <p>${proofMode?'One acyclic graph of direct uses between study pages. Every arrow means an earlier study supplied a named result to a proof in the next. This says nothing about how declarations compose within a page.':esc(data.scopeRule)}</p>
 ${proofMode?'':`<div class="two">${data.scopes.map((s,j)=>`<label class="plan"><input type="checkbox" class="mode" value="${j}" ${modes.includes(String(j))?'checked':''}> <b>${s.name}</b><p>${esc(s.why)}</p><div class="upper">${s.steps.map(a=>a.join(' → ')).join(' &nbsp; · &nbsp; ')}</div></label>`).join('')}</div>`}
 <div class="flow choices">${picker('from',from,'Proposed prior study')}<button class="outline" data-action="swap">Swap ⇄</button>${picker('to',to,'Would come before')}</div>
 <div class="flow"><button class="text" data-action="self">Try a self-loop</button>${proofMode?'<a href="#gate?plans=proof&from=79&to=92">A recorded arrow</a>':'<a href="#gate?from=151&to=25">Two different answers</a><a href="#gate?from=25&to=4&plans=0">A way back</a><a href="#gate?from=1&to=151">A shortcut</a>'}</div>
 <div class="story"><div class="upper">Proposed · #${num(from)} → #${num(to)}</div><h2 aria-live="polite">${r.verdict}</h2><p>${verdict[r.verdict]}</p>
 ${r.records.map(u=>`<section class="witness"><h3>${esc(u.scope)} · ${u.type}</h3>${u.path?`<p>Return path · ${u.path.length-1} step${u.path.length===2?'':'s'}</p><div class="flow">${u.path.map(i=>tinyLink(i)).join(' → ')}</div>`:u.cut?`<p>Starting from #${num(to)}, these are all the reachable pages. No arrow leaves the set, and it excludes #${num(from)}.</p><div class="trail">${u.cut.map(i=>`<a href="${link(i)}">#${num(i)}</a>`).join('')}</div>`:`<p>${esc(u.reason)}</p>`}</section>`).join('')}
 <div class="flow"><button data-action="saveTest" class="outline">Save this test</button><a href="#peach/151">Read #151</a><a href="specimen-151/index.html">Test the original proof graph ↗</a></div></div><div id="batch" class="story"></div></section>`;
 let update=(f,t)=>{let selected=proofMode?'proof':$$('.mode:checked').map(a=>a.value).join(',');location.hash='gate?plans='+selected+'&from='+f+'&to='+t};
 for(let a of $$('.mode,#from,#to'))a.onchange=()=>update($('#from').value,$('#to').value);
 $('[data-action=swap]').onclick=()=>update(to,from);$('[data-action=self]').onclick=()=>update(from,from);
 const graphs=proofMode?[{name:'Used by',steps:links.filter(e=>e.kind==='proof').map(e=>[e.from,e.to])}]:data.scopes.filter((s,j)=>modes.includes(String(j)));
 batchPanel(graphs);
 $('[data-action=saveTest]').onclick=()=>download('arrow-'+from+'-'+to+'.json',{...r,graphs});
}
function key(){
 M.innerHTML=header('How to read the guide','A star rates an idea','You can notice something at one star and still need five stars to understand why it always works.')+`
 <div class="shell block"><div class="two"><div><h2>What you bring</h2>${data.depths.map((n,j)=>`<p><b>${stars(j+1)} ${n}</b><br>${data.depthNotes[j]}</p>`).join('')}</div><div class="sheet"><h2>What to check</h2>
 <p>Try the suggested move. Can you say what changed, what stayed fixed and one thing you still cannot tell? The stars describe the simplest explanation that keeps all three.</p><p>First look rates the opening move. Background lists concepts worth bringing. Proof effort concerns the argument or check. Route length counts earlier stops in a particular walk.</p>
 <p>The questions, walks and ratings are editorial. A published study may group several experiments. “Open” means left open in that study at this edition. Another source may have gone further.</p>
 <p>A Lean card points to selected formal results. A mixed card also uses measurements, calculations or an implementation. A demonstration lets you test a case. Check the record type before relying on a pass.</p></div></div>
 <section class="story"><h2>Evolution key</h2>${legend()}<p>Each study keeps its accession number. The first 150 follow the preserved release register. #151 retains its existing number. Neither numbering nor workshop order establishes ancestry.</p><a href="#evolution">See how arrows were earned →</a></section><div class="story"><h2>Field terms</h2>${gloss()}</div>
 <p><a href="README.md">About this edition</a> · <a href="catalog.json">Catalog JSON</a> · <a href="directory.html">All entries without scripts</a></p></div>`
}
function download(name,obj){
 let a=document.createElement('a'),u=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)],{type:'application/json'}));
 a.href=u;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(u),8000);
}
async function importList(e){
 let f=e.target.files[0];if(!f)return;
 try{if(f.size>40000)throw Error();let a=JSON.parse(await f.text());if(a.format!==storeKey||!Array.isArray(a.ids)||!a.ids.every(i=>byID.has(i)))throw Error();for(let k of a.ids)read.add(k);save();route();announce('Reading lists combined.')}catch{announce('Choose a saved Peachédex reading list. No marks changed.')}
}

function route(){
 if(draw.open)draw.close();
 let [pagePath,query]=location.hash.slice(1).split('?'),[view,idx,tab]=pagePath.split('/'),arg=new URLSearchParams(query),c=byID.get(+idx);
 if(view==='main'){M.focus();return}
 if(!view)view='collection';
 let isCollection=['collection','open','family','journal'].includes(view);
 document.title=(c?c.title+' · ':'')+'Peachédex · Field guide';
 $$('nav a,#readNav').forEach(a=>{let selected=({'trace':'evolution','tree':'evolution','gate':'evolution','family':'families','peach':'collection'}[view]||view)===a.getAttribute('href').slice(1);if(selected)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current')});
 if(view==='gaps')gapPage(idx,arg);
 else if(view==='baskets')lawShelf(arg);
 else if(view==='trace'){
  trace(arg);
  const rw=gapJump(+$('#traceFrom').value,+$('#traceTo').value);
  if(rw) $('.story').insertAdjacentHTML('afterbegin',rw)
 }
 else if(view==='walks')walks();
 else if(view==='families')families();
 else if(view==='evolution')evolution();
 else if(view==='tree'&&c){M.innerHTML='<section class="shell block" id="network"></section>';network(c,Object.hasOwn(K,arg.get('kind'))?arg.get('kind'):'')}
 else if(view==='key')key();
 else if(view==='gate')gate(arg);
 else if(view==='peach'&&c)page(c,['proof','evolution','basket'].includes(tab)?tab:'');
 else if(isCollection){
  if(view==='family'){let name;try{name=decodeURIComponent(idx)}catch{}if(!Object.hasOwn(data.families,name)){location.hash='families';return}arg.set('family',name)}
  collection(view,arg);
  if(view==='collection')origin=location.hash;
 }else M.innerHTML=header('Unrecognized address','That page is missing')+'<div class="shell block"><a href="#collection">Return to the collection</a></div>';
 let retain=currentRoute==='gaps'&&view==='gaps'||currentRoute==='trace'&&view==='trace'||currentRoute==='gate'&&view==='gate'||currentRoute==='tree'&&view==='tree';
 if(retain&&view==='tree')window.scrollTo(0,0);
 if(!retain){
  M.focus({preventScroll:true});
  if(isCollection&&location.hash===previousQuery&&scrollYOnExit>0)window.scrollTo(0,scrollYOnExit);
  else if(view==='collection'&&query)$('#shelf').scrollIntoView();
  else window.scrollTo(0,0);
 }
 currentRoute=view;
}
// The sandbox blocks sibling file links. Offer them in the local reader instead.
function elevatorNav(c){
 const ids=[155,156,157];
 if(location.protocol!=='file:'||!ids.includes(c.id))return '';
 const home=c.companions.find(a=>a.path.endsWith('/index.html'));
 const parts=ids.map((id,k)=>{
  const part=byID.get(id),label='0'+(k+1)+' · '+part.title;
  return id===c.id?`<strong aria-current="page">${esc(label)}</strong>`:source(part.experiment,label)
 });
 return `<div class="row flow small" role="navigation" aria-label="Elevator trilogy">${source(home,'Elevator trilogy')}${parts.join('')}${source({path:home.path+'#recipe'},'Recipe')}</div>`
}
function onAction(b){
 const act=b.dataset.action,i=+b.dataset.id;
 if(act==='random'){let n=+location.hash.split('/')[1],a=list.filter(x=>x.id!==n);location.hash=link(a[Math.floor(Math.random()*a.length)].id)}
 if(act==='entryDownload')download('peach-'+num(i)+'.json',{edition:data.edition,card:byID.get(i),basket:basketInfo(byID.get(i)),edges:links.filter(e=>e.from===i||e.to===i)});
 if(act==='useDownload')pairUses(b.dataset.key);
 if(act==='branch')location.hash='tree/'+$('#choose').value;
 if(act==='focus')location.hash='tree/'+i+($('#relKind').value?'?kind='+$('#relKind').value:'');
 if(act==='detail'){let e=b.dataset.edge.split(',').map(s=>links.find(x=>x.id===s));panel('Evidence for the link',e.map(receipt).join('').replaceAll('id="e-','id="modal-e-'))}
 if(act==='pick'){
  const a=byID.get(i).practice,yes=a.correct===+b.dataset.index;
  for(let x of $$('.practice button'))x.setAttribute('aria-pressed',String(x===b));
  $('#feedback').innerHTML='<p class="witness"><b>'+(yes?'That works.':'Try another reading.')+'</b> '+esc(a.reason)+'</p>'
 }
 if(act==='lab'){
  let slot=$('#lab'),c=byID.get(i);
  if(!slot.firstChild){
   slot.innerHTML=`<div class="row"><h3>${esc(c.title)}</h3><div class="flow">${openStudy(c)}<button data-action="lab" data-id="${i}" class="outline">Close ${icon('close')}</button></div></div>${elevatorNav(c)}<iframe src="${c.experiment.path}" sandbox="allow-scripts allow-downloads allow-forms" title="Original study · ${esc(c.title)}"></iframe>`;
   slot.scrollIntoView({block:'start'})
  }else{slot.innerHTML='';$('[data-action=lab]').focus()}
 }
 if(act==='think'){let n=$('#prediction');n.hidden=!n.hidden;b.textContent=n.hidden?($('.practice')?'Make a note':'Make a prediction'):'Hide note';if(!n.hidden)$('#myguess').focus()}
 if(act==='legend')panel('How the arrows work',legend());
 if(act==='gloss')panel('Field terms',gloss());
 if(act==='close')draw.close();
 if(act==='mark'){if(read.has(i))read.delete(i);else read.add(i);save();b.outerHTML=mark(i);$('.readbtn').focus({preventScroll:true});announce((read.has(i)?'Marked read':'Mark removed')+(storageOK?'':' for this tab only'))}
 if(act==='prev'||act==='next'){feature=(feature+(act==='prev'?-1:1)+featured.length)%featured.length;$('#spotlight').innerHTML=spotlight();$('[data-action='+act+']').focus({preventScroll:true});announce(byID.get(featured[feature]).title)}
 if(act==='reset'){$$('#filters input,#filters select').forEach(el=>el.value='');search();$('#find').focus()}
 if(act==='export')download('Peachedex-reading.json',{format:storeKey,ids:[...read].sort((a,b)=>a-b)});
 if(act==='import')$('#upload').click()
}
document.addEventListener('click',e=>{
 let a=e.target.closest('a[href^="#"]');
 if(a){
  if(a.classList.contains('skip')){e.preventDefault();M.focus();return}
  if(draw.open)draw.close();
  if(['collection','family','open','journal'].includes(currentRoute)){previousQuery=location.hash;scrollYOnExit=window.scrollY;if(currentRoute==='collection')origin=location.hash}
  if(a.getAttribute('href')===location.hash){e.preventDefault();window.scrollTo(0,0)}
 }
 let b=e.target.closest('button[data-action]');if(b)onAction(b);
});
draw.addEventListener('close',()=>{if(!draw.open)$('#drawerbody').replaceChildren()});
draw.addEventListener('click',e=>{if(e.target===draw)draw.close()});
window.addEventListener('hashchange',route);nav();route();
