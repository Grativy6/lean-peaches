'use strict';
const data = window.PEACHES, list=data.cards, links=data.edges, byID=new Map(list.map(c=>[c.id,c])), K=data.relationshipKinds, types=[...new Set(list.flatMap(c=>c.types))].sort();
const $=s=>document.querySelector(s), $$=s=>Array.from(document.querySelectorAll(s));
const esc=x=>String(x??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const draw=$('#drawer'), M=$('#main'), storeKey='peachedex.read.v1', num=i=>String(i).padStart(3,'0'), link=i=>'#peach/'+i;
const slug=x=>encodeURIComponent(x), fold=x=>String(x).normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().trim();
const icons={random:'M3 6h2c5 0 8 12 13 12h3m-3-3 3 3-3 3M3 18h2c2 0 3-1 5-4m4-5c2-3 3-3 7-3m-3-3 3 3-3 3',book:'M12 6C8 3 5 3 2 4v15c4-1 7 0 10 2 3-2 6-3 10-2V4c-4-1-7-1-10 2v15',read:'m4 12 5 5L20 6',search:'M19 10a8 8 0 1 1-16 0 8 8 0 0 1 16 0Zm-2 6 5 6',go:'M3 12h17m-7-7 7 7-7 7',back:'M21 12H4m7 7-7-7 7-7',arrow:'M5 19 19 5M6 5h13v13',mark:'M5 4q0-1 1-1h12q1 0 1 1v17l-7-5-7 5z',close:'m5 5 14 14M5 19 19 5',proof:'M6 4h12v16H6zM9 8h6m-6 5 2 2 4-4',history:'M3 12a9 9 0 1 0 3-6L3 9m0-5v5h5m4-2v5l4 2',math:'M3 9h18M3 15h18M8 20l8-16',reading:'M12 6C8 3 5 3 2 4v15c4-1 7 0 10 2 3-2 6-3 10-2V4c-4-1-7-1-10 2v15',analogy:'M14 12a6 6 0 1 1-12 0 6 6 0 0 1 12 0Zm8 0a6 6 0 1 1-12 0 6 6 0 0 1 12 0Z',branch:'M5 3v11c0 4 3 6 7 6h6M5 14c0-4 1-6 6-6h7M16 5l3 3-3 3m0 6 3 3-3 3',data:'M8 4H5v6l-2 2 2 2v6h3m8-16h3v6l2 2-2 2v6h-3'};
function icon(n){return `<svg aria-hidden="true" viewBox="0 0 24 24" class="icon"><path d="${icons[n]}"/></svg>`}
function stars(n){return `<span class="stars" aria-label="${n} of 5 stars">${'★'.repeat(n)}</span>`}
function badge(t){return `<a class="badge b${types.indexOf(t)%5}" href="#collection?type=${slug(t)}">${esc(t)}</a>`}
function panel(title,html){$('#drawerbody').innerHTML=`<div class="row"><h2 id="drawtitle">${esc(title)}</h2><button data-action="close" aria-label="Close" class="square">${icon('close')}</button></div>${html}`;draw.showModal();draw.scrollTop=0}
let read=new Set(),storageOK=true,timer,feature=0,comingBack=false;
try{let r=JSON.parse(localStorage.getItem(storeKey)||'[]');read=new Set(r.filter(x=>byID.has(x)))}catch{storageOK=false}
function announce(s){const b=$('#notice');b.textContent=s;b.classList.add('on');clearTimeout(timer);timer=setTimeout(()=>b.classList.remove('on'),2350)}
function nav(){ $('#readNav').innerHTML=icon('mark')+' <span>'+read.size+' read</span>';$('#readNav').setAttribute('aria-label','Reading record, '+read.size+' read');$('#random').innerHTML=icon('random')+'<span>Random</span>' }
function mark(i){return `<button class="readbtn ${read.has(i)?'checked':''}" aria-pressed="${read.has(i)}" data-action="mark" data-id="${i}">${icon(read.has(i)?'read':'mark')} ${read.has(i)?'Read':'Mark read'}</button>`}
function save(){try{localStorage.setItem(storeKey,JSON.stringify([...read]));storageOK=true}catch{storageOK=false}nav()}
function gloss(){return `<dl class="terms">${Object.entries(data.glossary).map(([n,d])=>`<dt>${esc(n)}</dt><dd>${esc(d)}</dd>`).join('')}</dl>`}
function tag(n){return `<span class="rel ${n}">${icon(n)} ${esc(K[n])}</span>`}
function options(arr,pick='',fallback=''){return (fallback?`<option value="">${esc(fallback)}</option>`:'')+arr.map(x=>{let [v,t]=Array.isArray(x)?x:[x,x];return `<option value="${esc(v)}" ${String(v)===String(pick)?'selected':''}>${esc(t)}</option>`}).join('')}
const allNames=list.map(c=>[c.id,'#'+num(c.id)+'  '+c.title]);
function select(title,id,opts,value,placeholder=''){return `<label class="select"><span>${esc(title)}</span><select name="${id}" id="${id}">${options(opts,value,placeholder)}</select></label>`}
const peachColors=[['#ffd89b','#ff9c57','#db5538','#983529'],['#fff0ae','#f9b94c','#dc7732','#93401e'],['#ffddd0','#fc9a7e','#cc4e45','#8c3141'],['#ffe0aa','#fa9952','#ce4840','#8e2d42'],['#fff2ba','#fccb78','#f08051','#a74c31'],['#ffdec2','#fd9d80','#e25b3d','#ab3c31']];
const shapes={fork:'M0 20V6L-16-9V-19M0 6 16-9V-19M0-8v-14',ring:'M19 0A19 19 0 1 1-19 0 19 19 0 1 1 19 0ZM-13 13 14-13M2-15l13 1-1 12',clock:'M20 0A20 20 0 1 1-20 0 20 20 0 1 1 20 0ZM0-14V0l10 6M0 17v3M-20 0h3M17 0h3',row:'M-20-12H8M-6 0H21M-20 12H3M15-15v6M-14-3v6M12 9v6',lens:'M-18-3a15 15 0 1 0 30 0 15 15 0 1 0-30 0ZM9 9l12 12M-8-3h10M-3-8V2',grid:'M-15-17h30v34h-30ZM-5-16v32M5-16v32M-15-6h30M-15 6h30M-14 6l9-12',mirror:'M0-21V21M-7-13l-13 13 13 13M7-13 20 0 7 13',triangle:'M0-21l22 36h-44ZM-11-3h22L0 15Z'};
const keySymbol=c=>data.families[c.family].symbol;
const ornament=c=>c.fruit==='basket'?(c.basket?'B'+String(c.basket).padStart(2,'0')+' · Lean + Rocq':'Pie fair · Lean + Rocq'):({pear:'Our first pear · Lean + Rocq',bell:'Christmas bell · Lean + Rocq'})[c.fruit];
function mini(c){
 if(c.fruit==='bell')return `<svg class="mini" viewBox="0 0 100 100" aria-hidden="true">
 <defs><linearGradient id="bell${c.id}" x1="0" x2="1"><stop stop-color="#a35124"/><stop offset=".33" stop-color="#ffef9d"/><stop offset=".62" stop-color="#f8b63d"/><stop offset="1" stop-color="#ac5620"/></linearGradient></defs>
 <circle cx="50" cy="17" r="11" stroke="#af6b28" stroke-width="5" fill="none"/><circle cx="50" cy="83" r="12" fill="#b9671b"/>
 <path d="M10 80C36 65 5 24 50 16C95 24 64 65 90 80Q50 91 10 80Z" fill="url(#bell${c.id})" stroke="#995014" stroke-width="1.5"/>
 <path d="M15 74Q50 83 85 74M50 36L33 65H67Z" fill="none" stroke="#81441b" stroke-width="3"/>
 <g fill="#63321a"><circle cx="50" cy="36" r="4"/><circle cx="33" cy="65" r="4"/><circle cx="67" cy="65" r="4"/></g>
 <path d="M49 20C17 -4 16 32 49 20C83 31 80 -3 49 20Z" fill="#ce4033" stroke="#ab2a1b" stroke-width="3"/></svg>`;
 if(c.fruit==='pear'||c.fruit==='basket')return `<svg class="mini" viewBox="0 0 100 100" aria-hidden="true">
 <defs><radialGradient id="pear${c.id}" cx=".33" cy=".34" r=".75"><stop stop-color="#fff8ae"/><stop offset=".54" stop-color="#c9df65"/><stop offset=".86" stop-color="#90b642"/><stop offset="1" stop-color="#48783d"/></radialGradient></defs>
 <path fill="#286547" d="M48 18Q25 23 13 5Q37 0 48 18"/><path stroke="#845d29" stroke-width="3.5" fill="none" d="M49 26Q50 8 62 4"/>
 <path d="M50 21C32 20 39 37 25 51C-2 83 34 98 51 93C82 99 94 69 74 50C63 39 68 20 50 21Z" fill="url(#pear${c.id})" stroke="#546e27" stroke-width="1.2"/>
 <path fill="none" stroke="#fffdda" stroke-width="2.5" stroke-linecap="round" d="M40 34Q39 43 31 50M25 59Q20 66 24 74"/>
 ${c.fruit==='basket'?`<path transform="translate(50 61) scale(.81)" d="${shapes[keySymbol(c)]}" stroke="#244c37" stroke-width="3.2" stroke-linecap="round" fill="none"/>`:'<text x="50" y="75"  fill="#315839" font-family="Georgia,serif" font-size="38" text-anchor="middle">B</text>'} </svg>`;
 let k=c.id,h=peachColors[(k*5+c.depth)%6],d=keySymbol(c),r=(k*19%23)-11,n='f'+k;
 return `<svg class="mini" viewBox="0 0 100 100" aria-hidden="true"><defs><radialGradient id="${n}" cx=".29" cy=".24" r=".79">${h.map((t,i)=>`<stop offset="${[0,.5,.83,1][i]}" stop-color="${t}"/>`).join('')}</radialGradient></defs>
 <g transform="rotate(${r} 50 50)"><path fill="#2b6449" d="M48 26Q49 3 90 6Q80 27 48 26"/><path fill="#92a568" d="M48 25Q34 2 13 7Q23 24 48 25"/><path d="M50 28Q46 22 41 13M50 25L80 10" stroke="#997542" fill="none" stroke-width="2"/>
 <path d="M49 26C25 13 6 41 15 65Q21 84 49 93C69 89 84 67 85 49C85 24 62 16 49 26Z" stroke="${h[3]}" stroke-width=".9" fill="url(#${n})"/><path d="M49 26Q76 39 60 82Q80 39 49 26" fill="${h[3]}" opacity=".6"/>
 <path d="M24 37Q12 57 29 74M34 30l-4 2" stroke="#fff3bb" stroke-linecap="round" stroke-width="2" fill="none" opacity=".84"/></g>
 <g transform="translate(46 55) scale(.85)" stroke-width="2.8" stroke-linecap="round" stroke-linejoin="round" fill="none"><path d="${shapes[d]}" stroke="#8f3e22" opacity=".55" transform="translate(0 2)"/><path d="${shapes[d]}" stroke="#fff6d9"/></g></svg>`
}
function plate(c){let h=peachColors[(c.id*5+c.depth)%6],d=keySymbol(c);
 if(c.fruit==='basket')return window.PEAR.replaceAll('ENTRYID',num(c.id)).replace('ETCHING',`<g transform="translate(267 307) scale(2.4)" fill="none" stroke="#29482e" stroke-width="1.6" stroke-linecap="round"><circle r="27" stroke="#657d3d" stroke-width=".7"/><path d="${shapes[d]}"/></g>`);
 if(c.fruit==='bell')return window.BELL.replaceAll('ENTRYID',num(c.id)).replace('ETCHING','');
 if(c.fruit==='pear')return window.PEAR.replaceAll('ENTRYID',num(c.id)).replace('ETCHING',`<g transform="translate(267 310) scale(.86)">
 <g stroke="#42602e" stroke-width="2.6" fill="none"><path d="M-79 0H-40M39 0H80M-48-6l8 6-8 6M72-6l8 6-8 6"/><circle r="34"/><circle r="39" stroke-dasharray="1 6" stroke-linecap="round" stroke-width="1.5"/></g>
 <g font-family="Georgia,serif" font-size="29" text-anchor="middle" fill="#27472b"><text x="-95" y="9">A</text><text y="16" font-size="49">B</text><text x="95" y="9">C</text></g></g>`);
 let shape=`<g transform="translate(243 277) scale(2.7)" stroke-width="1.15" stroke-linecap="round" stroke-linejoin="round" fill="none"><path d="${shapes[d]}" stroke="#913821" opacity=".62" transform="translate(0 .85)"/><path d="${shapes[d]}" stroke="#fff9d7"/>${d==='fork'?'<g fill="#ffefb6" stroke="#b36129" stroke-width=".55"><circle cy="-20" cx="-16" r="2.2"/><circle cy="-20" cx="16" r="2.2"/><circle cy="20" r="2.2"/><circle cy="-10" r="1.6"/></g>':''}</g>`;
 let a=window.BRANCH.replaceAll('ENTRYID',num(c.id)).replace('ETCHING',c.id===151?'':shape);
 if(c.id!==151) ['#ffe4a7','#ffbc70','#e66442','#af412a'].forEach((v,j)=>a=a.replaceAll(v,h[j]));
 return a}
function card(c,opts={}){
 const first=opts.first,lead=opts.open?c.limit:c.question;
 return `<a class="card" href="${link(c.id)}" data-entry="${c.id}">
 <div class="row"><span class="num">№ ${num(c.id)}</span>${read.has(c.id)?'<span class="done">'+icon('read')+' Read</span>':''}<span class="minidepth">${stars(c.depth)} ${data.depths[c.depth-1]}</span></div>
 <div class="cardbody">${mini(c)}<div><div class="upper">${ornament(c)||esc(c.family)}</div><h3>${esc(c.title)}</h3></div></div>
 <p>${esc(lead)}</p><div class="cardend"><div>${c.types.slice(0,3).map(t=>`<span class="badge b${types.indexOf(t)%5}">${t}</span>`).join('')}</div>${icon('go')}</div></a>`
}
function cards(arr,options){return `<div class="cards">${arr.map(c=>card(c,options)).join('')}</div>`}
function header(label,title,hint=''){return `<div class="prelude"><div class="shell"><div class="upper">${esc(label)}</div><h1>${esc(title)}</h1>${hint?`<p class="lead">${esc(hint)}</p>`:''}</div></div>`}
const councilSeries=new Set([159,160,161,162,163,164,165]);
function crumbs(c){return `<div class="crumbs"><a href="#collection">Collection</a>${councilSeries.has(c.id)?' / <a href="#collection?q=Christmas%20Councils">The Christmas Councils</a>':''} / <a href="#family/${slug(c.family)}">${esc(c.family)}</a> / № ${num(c.id)}</div>`}
function help(){return '<button class="text" data-action="gloss">Field terms '+icon('book')+'</button>'}
function picker(id,val,label){return select(label,id,allNames,val)}

const featured=[1,17,34,55,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167],featureNotes=['Two reports say 17 is prime. Suppose one quotes the other. How many checks can you count?','Everyone sees the same public hold. Who gets to lift it when one person changes their mind?','Two balls can exchange velocities and pass three tests. Which measurement catches the sideways kick?','Your calculator objects. Lean hands you a zero. Look in the remainder before you ask for a refund.','Could this page require you to read it first? Walk the proposed arrow backwards and find out.','One audience says yes. One repair is still in doubt. Can a single observation settle both questions?','A reader stays three times as long. Did the long visit improve, or did the short visit get worse?','Each explanation is followed by a penalty. How many of those penalties came before the explanation for their own case?','Sixteen floors. One whole-meter display. Every floor reads zero. How many extra bits do you need?','The elevator rises a sixteenth of a meter per tick. Can you tell which floor you saw if someone shuffles the readings?','The clock skips two ticks between looks. Why can you still identify all sixteen floors? What happens if it skips three?','Six signs give the sales of neighboring bakers in pairs. Can one extra total bring back the whole leaderboard?','Two yes votes and a no. When can a confirmed refusal tell you more than another no?','Five seats at the deadline. One blank can leave a tie. How can a second blank settle the vote?','Same five seats, same two blanks. What changes if a vote can disappear after it arrives?','A says no and C says yes. Can adding a silent fifth name settle the vote?','Four names need two labels per reviewer. What happens when you add a fifth name?','Peach saw A → B. Pear saw B → C. Can two honest reviewers still be talking about different draws?','Peach and Pear agree on B. Give Bell a list of CA pairs. Can the three lists rule out every draw?','Seventeen stalls in a ring. Can changing the shape of the fair save a question?','The same three signs are covered. Change the rule and see who can tell what each baker sold.'];
for(const i of [212,168,169,170,187,197,211,213,214,229,238,244,249,263,271,277]){
 const c=byID.get(i);featured.push(i);featureNotes.push(c.question)
}
function spotlight(){
 let c=byID.get(featured[feature]);
 return `<div class="shell hero"><div class="intro"><span class="upper flourish">${ornament(c)||'A field guide to '+list.length+' mathematical studies'}</span>
 <h1>${esc(c.title)}</h1><p class="lead">${featureNotes[feature]}</p>
 <div class="flow"><a class="primary" href="${link(c.id)}">Explore #${num(c.id)} ${icon('go')}</a><a class="text" href="#walks">${icon('book')} Start a walk</a></div></div>
 <div class="visual"><a class="plateLink" href="${link(c.id)}" aria-label="Explore ${esc(c.title)}">${plate(c)}</a>
 <div class="rotate"><button class="square" data-action="prev" aria-label="Previous feature">${icon('back')}</button><span class="upper">Field pick ${feature+1} / ${featured.length}</span><button class="square" data-action="next" aria-label="Next feature">${icon('go')}</button></div></div></div>`
}
let search=null,scrollYOnExit=0,previousQuery='',currentRoute='',origin='';
const searchIndex=new Map(list.map(c=>[c.id,fold([c.original,c.title,c.aliases.join(' '),councilSeries.has(c.id)?'The Christmas Councils':'',c.question,c.move,c.plain,c.claim,c.limit,c.next,c.family,c.types.join(' '),c.proof?.name,c.proof?.qualified,c.project,c.experiment.path,c.kind,basketText(c),c.workshops.map(i=>'Workshop '+i).join(' ')].join(' '))]));
const numberOpts=data.depths.map((s,i)=>[i+1,'★'.repeat(i+1)+' '+s]);
function collection(mode,args){
 let open=mode==='open',journal=mode==='journal',scope=mode==='family'?args.get('family'):'';
 M.innerHTML=(open?header('Research notebook','Open questions','These studies record a gap, a boundary or a question for later work. Each belongs to its source edition. New questions suggested on a card are kept separate.'):journal?header('On this device','Your reading record','Only the entries you mark read appear here. A visit never marks one automatically.'):scope?header('Family of questions',scope,data.families[scope].question):'<section id="spotlight" class="spotlight">'+spotlight()+'</section>')+`
 ${mode==='collection'?`<section class="shell"><div class="shelfways">${data.depths.map((name,i)=>`<a href="#collection?depth=${i+1}" data-level="${i+1}">${stars(i+1)}<b>${esc(name)}</b><small>${list.filter(c=>c.depth===i+1).length} ${list.filter(c=>c.depth===i+1).length===1?'study':'studies'}</small></a>`).join('')}</div>
 <div class="orchardroute"><b>Inside a basket</b><div class="flow"><a href="#baskets">Search 3,954 paired results</a><a href="../examples/crab-apples/index.html">309 experiments</a><a href="../examples/crab-apples/forward/chords/index.html">Thirty Chords</a><a href="#collection?evidence=differ">Two disagreements</a><a href="#family/Sunflowers%20and%20shells">Sunflowers &amp; shells</a></div></div></section>`:''}
 <section class="shell block" id="shelf">
 ${scope?`<div class="row"><a class="text" href="#families">${icon('back')} All families</a><a class="text" href="#tree/${list.filter(c=>c.family===scope).sort(order)[0].id}">${icon('branch')} Follow this family</a></div>`:''}
 ${journal?`<div class="record row"><div><h2>${read.size} of ${list.length} read</h2><progress value="${read.size}" max="${list.length}"></progress><p class="small">${storageOK?'Stored in this browser. Moving the folder or opening it in another browser may start a new record.':'Storage unavailable. Save a copy before closing this tab.'}</p></div><div class="flow"><button class="outline" data-action="export">Save a copy</button><button class="outline" data-action="import">Add a saved list</button><input id="upload" hidden type="file" accept=".json"></div></div>`:''}
 <div class="shelftop row"><h2>${open?'Unresolved in the studies':journal?'Read entries':scope?'In this family':'The collection'}</h2><span class="upper" id="total" aria-live="polite"></span></div>
 <form id="filters" class="filters" role="search"><label class="search">${icon('search')}<input id="find" type="search" name="q" placeholder="Name, idea, lemma or #…" aria-label="Search the Peachédex" value="${esc(args.get('q'))}"></label>
 ${select('Central depth','depth',numberOpts,args.get('depth'),'All depths')}
 ${select('Mathematical type','type',types,args.get('type'),'All types')}
 ${scope?'':select('Family','family',Object.keys(data.families),args.get('family'),'All families')}
 ${select('Evidence','evidence',[['numeric','Numerical tests'],['table','Saved cases'],['prior','Earlier experiments'],['differ','Disagreements'],['body','Shared expression'],['name','Paired names']],args.get('evidence'),'All evidence')}
 ${select('Order','sort',[['','Depth first'],['id','Number'],['title','Name'],['first','First look']],args.get('sort'))}</form>
 <div class="row filterinfo"><span><a href="#key">How stars work</a> <span class="sub"> · The stars rate the idea. Each card also rates the first step and the proof.</span></span><button class="text" data-action="reset">Reset filters</button></div>
 <div id="matches"></div></section>`;
 search=()=>{
 let a=new FormData($('#filters')),q=fold(a.get('q')).replace(/peachedex/g,'').trim(),fields=Array.from(a.entries()).filter(([k,v])=>v),par=new URLSearchParams(fields).toString(),nr=/^(?:#|№|no\.?\s*)?0*(\d+)$/i.exec(q);
 const evidence=a.get('evidence');
 const match=c=>!evidence||(evidence==='prior'?basketInfo(c).checks.some(x=>!x.output):evidence==='table'?basketInfo(c).checks.some(x=>x.output):evidence==='numeric'?basketInfo(c).checks.length>0:evidence==='differ'?differs(c):basketInfo(c).kits.some(k=>inventory.kits[k.kit].rows[0].mode===evidence));
 $$('.shelfways a').forEach(el=>{if(el.dataset.level===a.get('depth'))el.setAttribute('aria-current','page');else el.removeAttribute('aria-current')});
 const ok=c=>match(c)&&(!scope||scope===c.family)&&(!journal||read.has(c.id))&&(!open||c.open)&&(!a.get('depth')||c.depth===+a.get('depth'))&&(!a.get('type')||c.types.includes(a.get('type')))&&(!a.get('family')||c.family===a.get('family'))&&(!q||(nr?(+nr[1]===c.id || (!q.startsWith('#')&&!q.startsWith('№')&&searchIndex.get(c.id).includes(q))):q.split(/\s+/).every(w=>/^b\d+$/.test(w)?c.basket===+w.slice(1):searchIndex.get(c.id).includes(w))));
 let arr=list.filter(ok),sort=a.get('sort');
 arr.sort((x,y)=>nr&&[x.id,y.id].includes(+nr[1])?Number(y.id===+nr[1])-Number(x.id===+nr[1]):sort==='id'?x.id-y.id:sort==='title'?x.title.localeCompare(y.title):sort==='first'?x.first-y.first||order(x,y):order(x,y));
 const numChecked=new Set(arr.flatMap(c=>basketInfo(c).checks.map(x=>x.record))).size;
 $('#total').textContent=arr.length+' '+(arr.length===1?'study':'studies')+' · '+numChecked+(numChecked===1?' experiment':' experiments');
 $('#matches').innerHTML=arr.length?cards(arr,{open}):`<div class="empty"><h3>${journal&&!read.size?'Your first page is waiting.':'No matches here.'}</h3>${journal&&!read.size?'<a href="#walks">Choose a beginner’s walk</a>':'<button class="text" data-action="reset">Show all on this shelf</button>'}</div>`;
 let target='#'+(scope?'family/'+slug(scope):mode)+(par?'?'+par:'');
 if(location.hash!==target){try{history.replaceState(null,'',target)}catch{}}
 };
 $('#filters').onsubmit=e=>{e.preventDefault();$('#matches a')?.focus()};
 $('#filters').oninput=()=>search();
 search();
 if(journal)$('#upload').onchange=importList;
}
function order(a,b){return a.depth-b.depth||a.id-b.id}
function walks(){
 M.innerHTML=header('Reading paths','Take a walk','Choose one question. Stop wherever you like. These are suggested routes, and every page is open from the start.')+'<div class="shell block">'+data.walks.map((w,n)=>`
 <section class="walk"><div class="row"><div><div class="upper">Walk 0${n+1} · ${w.ids.length} stops</div><h2>${esc(w.title)}</h2><p>${esc(w.intro)}</p></div><a class="outline" href="${link(w.ids.find(k=>!read.has(k))||w.ids[0])}">${w.ids.some(k=>read.has(k))&&!w.ids.every(k=>read.has(k))?'Continue':'Start here'} ${icon('go')}</a></div>
 <ol class="stops">${w.ids.map((id,i)=>{let c=byID.get(id);return `<li><a href="${link(id)}"><span class="num">${read.has(id)?'✓ ':''}№ ${num(id)}</span><h3>${esc(c.title)}</h3>${esc(w.steps[i])}</a></li>`}).join('')}</ol></section>`).join('')+'</div>'
}
function families(){
 M.innerHTML=header('A family follows a question','Families','Pick a question that interests you. Each family starts with its most accessible central idea.')+`<div class="shell block fams">${Object.entries(data.families).map(([n,f])=>{const a=list.filter(c=>c.family===n).sort(order);return `<a class="family" href="#family/${slug(n)}"><div class="row">${mini(a[0])}<span class="upper">${a.length} studies</span></div><h3>${esc(n)}</h3><p>${esc(f.question)}</p><span class="text">Begin at #${num(a[0].id)} ${icon('go')}</span></a>`}).join('')}</div>`
}
function source(a,title){return `<a class="source" href="${esc(a.path)}" target="_blank" rel="noopener">${esc(title)} ${icon('arrow')}</a>`}
const github=a=>`<a class="sub" href="${esc(a.permalink||a.url)}" target="_blank" rel="noreferrer">GitHub ${a.line?'L'+a.line:''} ↗</a>`;
function openStudy(c){
 let dst=c.interactive?c.experiment:c.companions.find(a=>a.path.endsWith('.html'))||c.experiment;
 return `<a class="primary" target="_blank" rel="noopener" href="${esc(dst.path)}">${c.interactive?'Try the experiment':dst.path.endsWith('.html')?'Try the companion':'Open the study'} ${icon('arrow')}</a>`
}
function depth(c){
 return `<details class="measure"><summary><div class="shell meters">${[['First look',stars(c.first)+' '+data.depths[c.first-1]],['Core idea',stars(c.depth)+' '+data.depths[c.depth-1]],['Background',c.background.length?'See '+c.background.length+' concept'+(c.background.length!==1?'s':''):'No prior peach'],['Proof effort',esc(c.difficulty)]].map(([a,b])=>`<span><small class="upper">${a}</small><b>${b}</b></span>`).join('')}<strong>Why these ratings? <i>⌄</i></strong></div></summary>
 <div class="shell explain"><div><b>First look</b><p>${esc(c.move)}</p></div><div><b>Central idea</b><p>${esc(c.why)}</p></div><div><b>Bring with you</b><p>${esc(c.background.join(' · ')||'No prior peach required.')}</p></div><div><b>Verification</b><p>${esc(c.effort)}</p></div></div></details>`
}
function prediction(c){
 if(c.practice){
 let t=c.practice;return `<div class="practice"><h3>${esc(t.question)}</h3><div class="flow">${t.options.map((msg,j)=>`<button class="outline" aria-pressed="false" data-action="pick" data-id="${c.id}" data-index="${j}">${esc(msg)}</button>`).join('')}</div><div id="feedback" role="status"></div></div>`
 }
 return ''
}
function insight(c){
 let routes=c.routes.map(r=>data.walks.find(w=>w.title===r.walk));
 return `<div class="two"><section><div class="upper">01 &nbsp; / &nbsp; Try it first</div>${c.practice?prediction(c):`<h2 class="move">${esc(c.move)}</h2>`}<div class="flow"><button class="text" data-action="think">${c.practice?'Make a note':'Make a prediction'}</button>${c.interactive?`<button class="text" data-action="lab" data-id="${c.id}">Open here ${icon('arrow')}</button>`:openStudy(c)}</div>
 <div id="prediction" hidden><label for="myguess">My prediction</label><textarea id="myguess" placeholder="What do you think will change?" rows="3"></textarea><span class="small">Only on this page. Leaving clears the note.</span></div></section>
 <div class="sheet"><div class="row"><span class="upper">02 &nbsp; / &nbsp; What survived?</span><b class="small">${c.kind==='Mixed'?'Lean + example':c.kind}</b></div>
 <details id="answer"><summary>Reveal the result</summary><p class="lead">${esc(c.plain)}</p>${c.claim===c.plain?'':`<h3>What the study establishes</h3><p>${esc(c.claim)}</p>`}<div class="boundary"><b>${c.open?'Open in this study':'Where the claim stops'}</b><p>${esc(c.limit)}</p></div>
 <a class="text" href="${link(c.id)}/proof">Inspect the evidence ${icon('go')}</a></details><p class="small hint">Take a guess first, or go straight to the evidence.</p></div></div><div id="lab"></div>
 <div class="orchardroute"><b>🍑 Lean &nbsp; 🍐 Rocq &nbsp; 🦀🍎 Python + Rust</b><a href="${toBasket(c.id)}">${differs(c)?'Inspect the disagreement':'Open the basket'} ${icon('go')}</a></div>
 ${c.id===36?`<p class="aside"><b>Thirty Chords</b> · Two settings give thirty lines of length two. <a href="../examples/crab-apples/forward/chords/index.html">Rotate the vertices</a> and find the shorter lines.</p>`:''}
 ${c.id===158?`<p class="aside">Grown by seed01 from the elevator recipe. ${source(c.companions.find(a=>a.path.endsWith('/PieFair.html')),'Open the agent’s original experiment')}</p>`:''}
 ${c.id===151?'<p class="aside"><a href="specimen-151/index.html">Visit the original illustrated plate →</a> &nbsp; All 50 proof entries, the loop experiment and the original receipts.</p>':''}
 <div class="nextbox"><div class="upper">A question to take with you</div><h2>${esc(c.next)}</h2><span class="small">A suggested experiment. ${c.open?'See the result above for the separate question recorded by the study.':'No claim of novelty.'}</span></div>
 <div class="row"><h2>Where next?</h2><a class="text" href="${link(c.id)}/evolution">${icon('branch')} All connections</a></div>
 <div class="flow routes">${routes.map(w=>{const i=w.ids.indexOf(c.id),n=w.ids[i+1];return `<div><a href="#walks">${esc(w.title)}</a> · ${i} earlier step${i===1?'':'s'} on this optional walk. ${n?`Next &nbsp; ${tinyLink(n)}`:'Last stop.'}</div>`}).join('')||'<span>No required starting point recorded. These connections are possible ways forward.</span>'}</div>
 ${related(c)}`
}
function tinyLink(id){return `<a href="${link(id)}">#${num(id)} · ${esc(byID.get(id).title)}</a>`}
function related(c){
 let a=links.filter(e=>[e.from,e.to].includes(c.id)), suggestions=[...new Set(a.sort((x,y)=>Number(y.from===c.id)-Number(x.from===c.id)).map(e=>e.to===c.id?e.from:e.to))].slice(0,3);
 return cards(suggestions.map(i=>byID.get(i)))
}

const lab='../examples/warning-lab/',urlbase='https://github.com/Grativy6/lean-peaches/blob/'+data.register.pins['lean-peaches']+'/examples/warning-lab/';
function decl(name,p,line){return `<a class="code" target="_blank" rel="noopener" href="${lab+esc(p)}" title="Open local file">${esc(name)}</a> <a href="${urlbase+esc(p)}#L${line}" target="_blank" rel="noreferrer" class="small">L${line} ↗</a>`}
function proof(c){
 let r=c.record, t=c.proof;
 return `<div class="row"><h2>${t?'From claim to source':'Inspect the evidence'}</h2>${help()}</div>
 <div class="two audit"><article><div class="upper">${esc(c.kind==='Mixed'?'Lean and worked examples':c.kind)}</div><h3>The claim</h3><p>${esc(c.claim)}</p><b>How to check</b><p>${esc(c.effort)}</p>
 <b>${c.open?'Left open in this edition':'Limits'}</b><p>${esc(c.limit)}</p>
 ${t?`<details open><summary>Selected declaration</summary><p class="small">A source excerpt from the study. A card can draw on several results.</p><pre><code>${esc(t.statement)}</code></pre><div class="row">${source(t,t.path.split('/').pop()+' · line '+t.line)} ${github(t)}</div></details>`:''}
 </article><aside class="sheet"><div class="upper">Original materials</div><h3>Read and replay</h3>
 ${[[c.experiment,c.interactive?'Experiment':'Study'],[c.guide,'Reading guide'],[r,r.note],...c.companions.map(a=>[a,a.label])].filter(([a],i,x)=>x.findIndex(([b])=>b.path===a.path)===i).map(([a,name])=>`<div class="sourceLine"><div class="row">${source(a,name)} ${github(a)}</div><code>${esc(a.path.split('/').slice(-2).join('/'))}</code></div>`).join('')}
 ${c.id===151?'<p><a href="specimen-151/index.html">All 50 results and the proof graph →</a></p>':''}
 <h3>Provenance</h3><p class="small">${esc(c.credit.summary)}</p>
 <div class="flow">${c.credit.location?source(c.credit.location,'Credit in context')+github(c.credit.location):''}</div>
 <p class="small">${esc(c.project)} · ${esc(c.workshopNote)} ${c.workshops.join(', ')}</p>
 <code class="digest">${c.revision||data.register.pins[c.project]}</code>
 <div class="flow"><button class="text" data-action="entryDownload" data-id="${c.id}">Entry JSON ↓</button><a href="guide/${num(c.id)}.md">Markdown</a><a href="directory.html#p${num(c.id)}">Plain view</a></div></aside></div>
 <p class="aside">Source signatures, saved runs and new checks answer different questions. The selected name is a starting point. <a href="#key">Read the verification key</a> or <a href="${link(c.id)}/evolution">trace the connections</a>.</p>`
}
function page(c,tab){
 let tabs=[['','Try it'],['basket','Basket'],['evolution','Evolution'],['proof','Sources']];
 M.innerHTML=`<div class="specIntro ${tab?'compact':''}"><div class="shell">${crumbs(c)}<div class="hero"><div class="intro"><div class="upper flourish">№ ${num(c.id)} · ${ornament(c)||esc(c.family)}</div><h1 class="${c.title.length>22?'long':''}">${esc(c.title)}</h1>
 <div class="flow badges">${c.types.map(badge).join('')}</div>${!tab?`<p class="lead">${esc(c.question)}</p><div class="flow">${openStudy(c)}<a class="text" href="../examples/crab-apples/index.html#${num(c.id)}">${basketInfo(c).checks.some(x=>x.output)?'Try a saved case':'Compare the readers'} ${icon('go')}</a><a class="text" href="${link(c.id)}/evolution">Follow the evolution ${icon('branch')}</a></div>`:''}</div>
 ${tab?'':`<figure class="visual">${plate(c)}<figcaption class="upper">Fig. ${num(c.id)} &nbsp; / &nbsp; ${esc(c.family)}</figcaption></figure>`}</div></div></div>
 ${!tab?depth(c):''}
 <div class="shell tabrow">${tabs.map(([k,title])=>`<a href="${link(c.id)+(k?'/'+k:'')}" ${k===tab?'aria-current="page"':''}>${title}</a>`).join('')}${mark(c.id)}</div>
 <section class="shell block">${tab==='basket'?basketPane(c):tab==='proof'?proof(c):tab==='evolution'?'<div id="network"></div>':insight(c)}
 <div class="row ends">${c.id>1?`<a href="${link(c.id-1)}">${icon('back')} #${num(c.id-1)}</a>`:'<span></span>'}<a href="${origin||'#collection'}">Back to collection</a>${c.id<list.length?`<a href="${link(c.id+1)}">#${num(c.id+1)} ${icon('go')}</a>`:'<span></span>'}</div></section>`;
 if(tab==='basket')wireBasket(c);
 if(tab==='evolution')network(c,'');
}
function receipt(e){
 let t=e.locator,proof=e.kind==='proof',why=e.why;
 return `<article class="edge" id="e-${e.id}"><div class="row">${tag(e.kind)}<small>${esc(e.date||e.scope)}</small></div>
 <h3>${tinyLink(e.from)} ${e.kind==='analogy'?' ··· ':' → '} ${tinyLink(e.to)}</h3><p>${esc(why)}</p>
 ${t?`<div class="witness"><q>${esc(t.quote)}</q> · ${source(t,t.path.split('/').pop()+' L'+t.line)} · ${github(t)}</div>`:''}
 ${proof?`<details><summary>${e.count} direct reference${e.count===1?'':'s'} · show the names</summary><p class="small">Each row shows one exact use. Local file first, pinned GitHub line second.</p>
 ${e.examples.map(([c,n,f,a,g,b])=>`<p>${decl(n,g,b)} uses ${decl(c,f,a)}</p>`).join('')}<button class="text" data-action="useDownload" data-key="${e.id}">Save ${e.count} in JSON ↓</button></details>`:''}</article>`
}
function legend(){return Object.keys(K).map(k=>`<div class="legendrow">${tag(k)} <p>${esc(data.legend[k])}</p></div>`).join('')}
function group(c,side,arr){
 const neighbors=new Map();
 for(let e of arr){let i=e.to===c.id?e.from:e.to;if(!neighbors.has(i)) neighbors.set(i,[]);neighbors.get(i).push(e)}
 return `<div class="side ${side}"><div class="upper">${side==='left'?'Coming in':side==='right'?'Leading out':'Similar structures · no direction'}</div>
 ${neighbors.size?[...neighbors].map(([i,ee])=>`<div class="nodebox"><button class="node" data-action="focus" data-id="${i}"><b>#${num(i)} · ${esc(byID.get(i).title)}</b>${ee.map(e=>tag(e.kind)+(e.count?' <small>× '+e.count+'</small>':'')).join(' ')}</button><button class="wire ${ee[0].kind}" data-action="detail" data-edge="${ee.map(e=>e.id).join(',')}" aria-label="Show relationship with #${i}">${side==='similar'?'···':'→'}</button></div>`).join(''):'<p class="small">No recorded link in this view.</p>'}</div>`
}
function network(c,filter){
 let all=links.filter(e=>e.from===c.id||e.to===c.id),current=all.filter(e=>!filter||e.kind===filter),a=current.filter(e=>e.to===c.id&&e.kind!=='analogy'),b=current.filter(e=>e.from===c.id&&e.kind!=='analogy'),comp=current.filter(e=>e.kind==='analogy');
 $('#network').innerHTML=`<div class="row"><h2>Explore the branches</h2><button class="text" data-action="legend">How to read this map ${icon('book')}</button></div>
 <div class="flow choices">${picker('focus',c.id,'Center on an entry')}${select('Connection','relKind',Object.entries(K).map(([k,v])=>[k,v+' ('+all.filter(e=>e.kind===k).length+')']),filter,'All connections ('+all.length+')')}<a href="#trace?from=${c.id}&to=${b.find(e=>e.kind==='proof')?.to||150}">Trace two studies →</a><a href="#gate?from=${c.id}&to=${c.id}">Test an arrow →</a></div>
 <p class="small">Choose a neighbor to recenter. Choose its arrow to inspect the evidence. Comparisons can run in a loop.</p>
 <div class="network">${group(c,'left',a)}<div class="center"><a class="node central" href="${link(c.id)}">${mini(c)}<span class="upper">№ ${num(c.id)}</span><h3>${esc(c.title)}</h3><span>Open the entry ↗</span></a></div>${group(c,'right',b)}</div>
 ${comp.length?group(c,'similar',comp):''}
 <div class="row summaryRow"><h2>${current.length} connection${current.length===1?'':'s'}</h2><a href="#evolution">See the longer trails →</a></div><p class="small">Two paths into the same page can serve different proofs. A single declaration that names both earns a joint use.</p>
 <div class="edges">${current.map(receipt).join('')||'<p>That kind of connection is unrecorded here. A blank leaves the question open.</p>'}</div>`;
 const route=()=>{let i=$('#focus').value,k=$('#relKind').value;location.hash='tree/'+i+(k?'?kind='+k:'')};$('#focus').onchange=route;$('#relKind').onchange=route;
}
function evolution(){
 let a=data.termAudit,r=a.walk,join=r.fanIn,hops=new Set(r.steps.map(t=>t.id)).size;
 M.innerHTML=header('Evolution · Inspect the arrows','When does a trail hold together?','Open a branch, trace one exact proof, or see why the longest route between pages needs a second look.')+`
 <div class="shell block"><div class="row"><div class="flow choices">${picker('choose',17,'Start anywhere')}<button class="primary" data-action="branch">Open the map ${icon('branch')}</button></div><a class="primary" href="#trace">${icon('proof')} Trace two studies</a><a class="outline" href="#gate">Test an arrow with #151</a></div>
 <a class="gapPill" href="#gaps/12-150">New · Could there be a missing proof? Test the 423 gaps with #151 →</a><div class="story"><div class="upper">01 / Follow a question</div><h2>Three lists. Three kinds of trouble.</h2>
 <p>A stretch of entries disappears. A reply can then be wrong. A later study adds a blank. The notes connect all three steps in this order.</p>
 <div class="ribbon">${[62,64,63].map((i,k)=>`<a href="#tree/${i}?kind=history"><span class="upper">${['Loss','A wrong answer','A blank as well'][k]}</span><h3>#${i} · ${esc(byID.get(i).title)}</h3></a>`).join('')}</div>
 <details><summary>Read the two historical links</summary>${links.filter(e=>e.kind==='history'&&[64,63].includes(e.to)).map(receipt).join('')}</details></div>
 <div class="story"><div class="upper">02 / Join the actual proofs</div><h2>${r.steps.length} declarations across ${hops} studies</h2>
 <p>Here each next proof names the exact declaration in the preceding step. ${r.internalSteps} steps stay inside a study. Follow the other ${r.pageChanges} across the orchard. <a href="#trace?from=116&to=150">Trace it yourself →</a></p>
 <ol class="steps">${r.steps.map((t,j)=>`<li><a href="#tree/${t.id}?kind=proof"><span class="num">#${num(t.id)}</span> ${esc(byID.get(t.id).title)}</a> ${decl(t.decl,t.file,t.line)}${j?`<a class="small" target="_blank" rel="noopener" href="${lab+esc(t.receipt)}">Audit record ↗</a>`:'<span class="small">Start here</span>'}</li>`).join('')}</ol>
 <p class="small">This trail maximizes the number of study changes among the named references assigned in this pass. The counts at the bottom define that scope.</p></div>
 <div class="story"><div class="upper">03 / Convergence</div><h2>Five studies meet in one proof</h2>
 <p>${decl(join.result[1],join.result[2],join.result[3])} in ${tinyLink(join.result[0])} names all six inputs below in the same proof body. Another proof might use a different combination.</p>
 <div class="join">${join.inputs.map(([i,n,f,l])=>`<div>${tinyLink(i)}<br>${decl(n,f,l)}</div>`).join('')}</div><p><a href="${lab+join.record}">Consumer record</a> · <a href="${r.joinFile}">All ${r.joins} named joins in JSON</a></p></div>
 <div class="story"><div class="upper">04 / What changes if we count pages?</div><h2>${r.pagePath.length-1} arrows. Check the middle of each page.</h2>
 <p>Allow a page to receive one result and send a different one, and this is the longest route in the recorded study graph. Every adjacent pair has evidence. The middle declarations need not match.</p>
 <div class="trail">${r.pagePath.map((i,j)=>`${j?'<button class="wire proof" data-action="detail" data-edge="proof-'+r.pagePath[j-1]+'-'+i+'" aria-label="Inspect proof link to '+i+'">→</button>':''}<a href="#tree/${i}?kind=proof" title="${esc(byID.get(i).title)}">#${num(i)}</a>`).join('')}</div>
 <p class="small">Each arrow opens the direct references. Each number opens its neighborhood.</p></div>
 ${census()}<div class="story"><h2>What the guide counted</h2><p>${a.named.toLocaleString('en-US')} named declarations across ${a.records} warning-lab records were inspected. ${a.locatedBatches} records had a specific page assignment across ${a.mapped} entries. This map retains ${a.uses.toLocaleString('en-US')} located cross-page uses, grouped into ${a.groups} study pairs. Shared folders and ambiguous ownership are never enough to draw a proof arrow.</p>
 ${legend()}<a class="text" href="#key">Read the full key →</a></div></div>`
}

// Compare paths between pages with actual chains in the named-constant graph.
let prepared;
function graphIndex(){
 if(prepared)return prepared;
 const {nodes,links:edges,records}=window.READS;
 const next=nodes.map(()=>[]),degree=new Int32Array(nodes.length),order=[];
 for(let [u,v,r] of edges){next[u].push([v,r]);degree[v]++}
 for(let u=0;u<nodes.length;u++)if(!degree[u])order.push(u);
 for(let i=0;i<order.length;i++)for(let [v] of next[order[i]])if(--degree[v]===0)order.push(v);
 if(order.length!==nodes.length)throw Error('Unexpected declaration cycle');
 let slots=new Set(nodes.map(t=>t[0]));
 return prepared={nodes,next,records,order,slots};
}
function continuous(from,to){
 const {nodes,next,records,order,slots}=graphIndex();
 if(!slots.has(from)||!slots.has(to))return null;
 let score=new Int32Array(nodes.length).fill(-1),back=new Int32Array(nodes.length).fill(-1),rec=new Int32Array(nodes.length),end=-1;
 for(let u of order){
  if(nodes[u][0]===from&&score[u]===-1)score[u]=nodes.length;
  if(score[u]===-1)continue;
  if(nodes[u][0]===to&&(end<0||score[u]>score[end]))end=u;
  for(let [v,r] of next[u]){
   let candidate=score[u]+(nodes[u][0]!==nodes[v][0]?nodes.length:0)-1;
   if(candidate>score[v]){score[v]=candidate;back[v]=u;rec[v]=r}
  }
 }
 let seq=[];
 for(let v=end;v>=0;v=back[v])seq.push([...nodes[v],back[v]!==-1?records[rec[v]]:'']);
 return seq.reverse();
}
function betweenPages(a,b){
 let reached=new Map([[a,[a]]]);
 for(let [v,path] of reached){
  if(v===b)return path;
  for(let e of links)if(e.kind==='proof'&&e.from===v&&!reached.has(e.to))reached.set(e.to,[...path,e.to])
 }
 return []
}
function census(){
 const x=data.termAudit.walk.pairs;
 return `<div class="pairdata"><div class="upper">The warning lab · ordered pairs of different studies</div><h2>Which of the ${x.total} routes carry a proof?</h2><p>Count each start and destination once, even if several paths connect them. Select a section to test an example.</p><div class="ruler">
 ${[['direct','Direct use',79,88],['indirectOnly','Through other proofs',8,125],['pageOnly','Page trail only',11,150]].map(([k,t,a,b])=>`<a style="flex:${x[k]}" href="#trace?from=${a}&to=${b}"><b>${x[k]}</b><span>${t}</span></a>`).join('')}</div>
 <p class="small">A direct use names a result on the starting page. An indirect use keeps the same declaration through every handoff. A page trail alone leaves a gap in that chain. <a href="data/pairs.json">Inspect every pair</a></p></div>`
}
function trace(arg){
 let a=+arg.get('from')||11,b=+arg.get('to')||150;
 if(!byID.has(a)||!byID.has(b)){a=11;b=150}
 let path=betweenPages(a,b),seq=continuous(a,b),changes=seq?.filter((s,j,t)=>j&&s[0]!==t[j-1][0]).length;
 let answer=a===b?'The same study':!seq?'Outside the mapped batches':seq.length?'An unbroken proof trail':path.length?'A page trail only':'No forward route recorded';
 let description=a===b?'The zero-step path needs no evidence of dependence. Try different endpoints to test a proof chain.':!seq?'At least one endpoint has no assigned named references here. Open the study to inspect its own evidence.':seq.length?'Every next proof directly names the result immediately before it. This route maximizes changes of study, favoring fewer declarations on a tie.':path.length?'Each arrow between pages has a receipt. The exact result handed into a middle page may differ from the one handed out. The first graph contains no such chain. See the wider search for this pair.':'No route connects these pages in this direction in the current proof-use graph. An absence in this index leaves other proofs possible.';
 M.innerHTML=header('Trace the evidence','Do the proofs connect?','Choose two studies. Follow the pages, then require every handoff to name the very result the next proof uses.')+`
 <div class="shell block">
 <div class="flow choices">${picker('traceFrom',a,'From')}<button class="outline" id="tswap">Swap ⇄</button>${picker('traceTo',b,'To')}</div>
 <div class="flow"><a href="#trace?from=11&to=150">An original gap</a><a href="#trace?from=116&to=150">A continuous chain</a><a href="#trace?from=79&to=88">A shortcut</a><a href="#evolution">All evolution types</a></div>
 <div class="story"><div class="upper">#${num(a)} → #${num(b)} · Recorded warning-lab proofs</div><h2>${answer}</h2><p>${description}</p>
 ${path.length&&a!==b?`<h3>Shortest page route</h3><div class="ribbon pathrow">${path.map((n,j)=>`<a href="#tree/${n}?kind=proof"><span class="num">#${num(n)}</span><h3>${esc(byID.get(n).title)}</h3></a>`).join('')}</div><div class="flow">${path.slice(1).map((n,j)=>`<button class="text" data-action="detail" data-edge="proof-${path[j]}-${n}">Inspect #${path[j]} → #${n} ${icon('proof')}</button>`).join('')}</div>`:''}
 ${seq?.length&&a!==b?`<h3 class="trailTitle">Exact sequence · ${changes} study change${changes===1?'':'s'}</h3><ol class="steps">${seq.map(([n,t,f,l,r])=>`<li><a href="#tree/${n}?kind=proof"><span class="num">#${num(n)}</span> ${esc(byID.get(n).title)}</a>${decl(t,f,l)}${r?`<a href="${lab+esc(r)}" class="small" target="_blank" rel="noopener">Audit record ↗</a>`:'<span class="small">Start here</span>'}</li>`).join('')}</ol>`:''}</div>
 ${census()}<div class="aside">Only direct references between assigned named declarations enter this search. Helpers outside those lists and unassigned batches are omitted. <a href="data/declarations.json">See the exact graph</a> · <a href="#key">Reading key</a></div>
 <div class="flow"><a href="${link(a)}">Read #${num(a)}</a><a href="${link(b)}">Read #${num(b)}</a><button id="saveTrace" class="outline">Save comparison</button></div></div>`;
 const go=(u,v)=>{location.hash='trace?from='+u+'&to='+v};
 $('#traceFrom').onchange=$('#traceTo').onchange=()=>go($('#traceFrom').value,$('#traceTo').value);
 $('#tswap').onclick=()=>go(b,a);
 $('#saveTrace').onclick=()=>download('trail-'+a+'-'+b+'.json',{edition:data.edition,from:a,to:b,scope:'Named uses in the assigned warning-lab batches',answer,description,shortestPagePath:path,sequenceFields:['entry','name','file','line','receipt'],root:lab,namedRoute:seq});
}

// Repeat the single-link test inside one complete hypothetical graph at a time.
function proposedBatch(steps,arrows){
 let alone=arrows.map(([u,v])=>probe(steps,u,v)),checked=[];
 if(!arrows.length||alone.some(s=>s.type==='Present')||new Set(arrows.map(x=>x.join(','))).size!==arrows.length)return {type:'No verdict',alone,checked};
 let prefix=steps.slice();
 for(const [u,v] of arrows){
  const result=probe(prefix,u,v);
  checked.push({arrow:[u,v],...result});
  if(result.type==='Blocked')return {type:'Blocked',alone,checked};
  prefix.push([u,v]);
 }
 return {type:'Clear',alone,checked}
}
function batchPanel(graphs){
 const host=$('#batch');
 host.innerHTML=`<details><summary>What if we add two arrows at once?</summary><p>Try #017 → #042 and #042 → #017. Could each fit alone? Use the selected scope above. Both arrows must be new and distinct.</p>
 <div class="two">${[17,42].map((a,i)=>`<div class="pickpair">${picker('start'+i,a,'Arrow '+(i+1)+' · from')}${picker('end'+i,59-a,'To')}</div>`).join('')}</div><div id="paired" aria-live="polite"></div><button class="outline" id="savepair">Save both tests</button>
 <p class="small">A finite calculation using the single-arrow rule. It tests the first arrow, then the second in a copy that contains the first. Each row uses one intact graph. No new Lean theorem is claimed.</p></details>`;
 function pair(){
  const changes=[0,1].map(j=>[+$('#start'+j).value,+$('#end'+j).value]),rec=graphs.map(g=>({name:g.name,...proposedBatch(g.steps,changes)})),types=new Set(rec.map(r=>r.type));
  let result=!types.size||types.has('No verdict')?'No verdict':types.size===2?'Mixed':rec[0].type;
  $('#paired').innerHTML=`<h3>Together · ${result}</h3>`+rec.map(r=>`<div class="witness"><b>${esc(r.name)}</b><p>Tested separately · ${r.alone.map(e=>e.type).join(' and ')}<br>Tested together · ${r.type}</p>
  ${r.checked.map(s=>`<p>Arrow ${s.arrow.join(' → ')} · ${s.path?'Return path '+s.path.join(' → '):'Closed set {' + s.cut.join(', ') + '}'}</p>`).join('')||'<p>Choose two distinct, absent links.</p>'}</div>`).join('');
  $('#savepair').onclick=()=>download('two-arrows.json',{edition:data.edition,graphs,proposed:changes,verdict:result,records:rec})
 }
 for(let s of host.querySelectorAll('select'))s.onchange=pair;
 pair()
}
