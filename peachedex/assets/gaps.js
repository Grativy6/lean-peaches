'use strict';
// Only compare endpoint pairs that had a study trail but no named chain in edition one.
function pairUses(key) {
 const e=links.find(t=>t.id===key),g=window.READS;
 const uses=g.links.filter(([i,j])=>g.nodes[i][0]===e.from&&g.nodes[j][0]===e.to)
   .map(([i,j,k])=>({used:g.nodes[i],user:g.nodes[j],receipt:g.records[k]}));
 download(e.id+'.json',{sourceRoot:lab,columns:g.nodeFields,pair:e.id,edition:data.edition,uses});
}
function gapJump(a,b){
 const key=a+'-'+b, g=window.GAPS.inspected.cases[key];
 return g? `<div class="gapPill"><b>That was the first search.</b> <a href="#gaps/${key}">Check this pair against the wider record →</a></div>`:''
}
function gapPage(request,params){
 const all=window.GAPS,p=all.hypothetical,obs=all.inspected,G=window.READS,old=G.nodes;
 const keys=Object.keys(obs.cases).sort((x,y)=>parseInt(x)-parseInt(y)||+x.split('-')[1]-y.split('-')[1]);
 const names={recorded:'Restored target records',helper:'Through theorem helpers',value:'Through another local body',cut:'No path in the inspected bodies'};
 const titles={recorded:'A named link was missing.',helper:'A helper theorem carries the result.',value:'A local value connects the results.',cut:'The wider search ends at a cut.'};
 const optionsList=[['','All 423 pairs'],['blocked','Blocked inside pages · 6'],['mixed','Two possible histories · 417'],...Object.entries(names).filter(([k])=>obs.totals[k]).map(([k,t])=>[k,t+' · '+obs.totals[k]])];
 let sort=params.get('scope')||'';
 if(!optionsList.some(([v])=>v===sort))sort='';
 let choice=keys.filter(k=>!sort||(sort==='blocked'?p.blocked[k]:sort==='mixed'?p.mixed[k]:obs.cases[k].status===sort));
 const key=choice.includes(request)?request:choice[0], pair=key.split('-').map(Number),[a,b]=pair,index=choice.indexOf(key);
 const oldCase=p.blocked[key]||p.mixed[key],live=obs.cases[key],recovered=keys.length-obs.totals.cut;
 const jump=i=>'#gaps/'+choice[(i+choice.length)%choice.length]+(sort?'?scope='+sort:'');
 const title=k=>{let [x,y]=k.split('-').map(Number);return [k,'#'+num(x)+' → #'+num(y)+' · '+byID.get(x).title+' → '+byID.get(y).title]};
 const node=k=>{const [i,n,f,l]=old[k];return `<li><span class="num">#${num(i)}</span> ${decl(n,f,l)}</li>`};
 const body=k=>{const [f,n,t]=all.display[k];return `<li><span class="small">${esc(t)}</span> <a class="code" href="${lab+esc(f)}" target="_blank" rel="noopener">${esc(n)}</a> <a class="small" href="${urlbase+esc(f)}" target="_blank" rel="noreferrer">GitHub ↗</a></li>`};
 const model=p.blocked[key]?`<h3>Blocked even with extra handoffs</h3>
 <p>All permitted transfers stay inside a set of ${p.transferCuts[a].length} arrival declarations. None belongs to #${num(b)}. The ${oldCase.returns.length} distinct attempted bridges at its boundary would each close a loop.</p>
 <details><summary>See the paths that stop the bridges</summary>${oldCase.returns.map(r=>`<p>The last declaration cannot feed the first. The reverse path already runs this way.</p><ol class="trailNames">${r.map(node).join('')}</ol>`).join('')}</details>`:
 `<h3>Two histories fit the rule</h3><p>The old graph alone stops short. Keep the same crossings but add ${oldCase.insert.length===1?'one missing link':oldCase.insert.length+' missing links'} inside the pages. Now a route fits without a cycle. These additions are hypothetical.</p>
 <details><summary>Inspect the proposed history</summary><ol class="trailNames">${oldCase.path.map((v,i)=>(oldCase.insert.some(([u,w])=>w===v&&u===oldCase.path[i-1])?'<li class="proposed">Hypothetical handoff ↓</li>':'')+node(v)).join('')}</ol></details>`;
 const actual=live.path?`<p>This chain appears in the pinned Lean values. Each later declaration directly references its predecessor. ${live.status==='value'?'At least one intermediate step is a definition or another local value. The chain includes more than theorem bodies.':''}</p><ol class="trailNames">${live.path.map(body).join('')}</ol><p><a href="${lab+esc(live.receipt)}">Open the consuming batch</a></p>`:
 `<p>Start from all ${obs.outputs[b].length} selected declarations on #${num(b)} and follow every recorded local dependency backwards. The set closes at ${obs.cuts[b].length} declarations and includes none of the ${obs.inputs[a].length} selected on #${num(a)}.</p><p>The missing chain is ruled out for these endpoints and these bodies. Other versions, new proofs or different starting declarations remain outside the test.</p>`;
 M.innerHTML=header('Free to Open · the 423 gaps','Where did the chain break?','A page can receive one result and send another. Can the exact result make the trip? Test a possible handoff, then inspect the actual declarations.')+`
 <section class="shell block">
 <div class="gapStats"><div><b>417</b> admit two histories</div><div><b>6</b> blocked with fixed crossings</div><div><b>${recovered}</b> real routes recovered</div><div><b>${obs.totals.cut}</b> closed by the wider search</div></div>
 <p class="small">The first two counts split the 423 by what could fit. The last two split the same 423 by what the larger evidence set contains. Adding all four would count every pair twice.</p>
 <div class="gapChoices">${select('Show','sortGaps',optionsList,sort)}${select('Pick a page pair','pickGaps',choice.map(title),key)}</div>
 <div class="row"><a class="text" href="${jump(index-1)}">${icon('back')} Previous</a><span class="small">${index+1} of ${choice.length}</span><a class="text" href="${jump(index+1)}">Next ${icon('go')}</a></div>
 <section class="gapStory"><div class="upper">#${num(a)} → #${num(b)}</div><h2>${titles[live.status]}</h2>
 <div class="flow">${tinyLink(a)} → ${tinyLink(b)} <a href="#trace?from=${a}&to=${b}">Original page trail</a></div>
 <div class="gapColumns"><section class="sheet"><div class="upper">01 / If crossings stay fixed</div>${model}
 <p class="small">Start with the original proof references. Keep all the arrows between pages fixed. Allow only new acyclic connections within a page. In the unchanged graph a closed set of ${p.baselineCuts[a].length} declarations certifies the gap.</p></section>
 <section class="sheet"><div class="upper">02 / What the larger record says</div><h3>${names[live.status]}</h3>${actual}</section></div>
 <div class="flow"><button class="primary" id="giveGaps">Save the two receipts</button>
 <a href="#gaps/12-150">The surprise at #012</a> <a href="#gaps/${keys.find(k=>obs.cases[k].status==='cut')}">A closed cut</a> <a href="#peach/151">Open #151</a></div></section>
 <section class="story"><h2>How could a blocked route reappear?</h2><p>A real declaration outside the first set can change which crossings exist. The second test reads all 167 pinned warning-lab records and their reachable local bodies. The same endpoint lists stay fixed. A declaration may be useful without being assigned to any page.</p>
 <p>We count occurrences in Lean values. File imports alone earn no arrow here. An occurrence shows use in a particular proof. Other proofs may take other paths. Neither test establishes who influenced whom.</p><div class="flow"><a href="audit/PageGap.lean">General Lean proof</a><a href="audit/README.md">Replay guide</a><a href="data/gaps.json">All receipts</a><a href="data/bodies.json">Local body graph</a><a href="#gate">Try a new arrow</a></div></section>
 </section>`;
 $('#sortGaps').onchange=()=>location.hash='gaps/auto?scope='+$('#sortGaps').value;
 $('#pickGaps').onchange=()=>location.hash='gaps/'+$('#pickGaps').value+(sort?'?scope='+sort:'');
 $('#giveGaps').onclick=()=>download('gap-'+key+'.json',{edition:data.edition,pair,graphs:['data/declarations.json','data/bodies.json'],sources:'data/assignments.json',
   fixedCrossings:{verdict:p.blocked[key]?'blocked':'mixed',baselineCut:p.baselineCuts[a],transferCut:p.blocked[key]?p.transferCuts[a]:undefined,receipt:oldCase},
   actual:{...live,input:obs.inputs[a],output:obs.outputs[b],backwardsCut:live.path?undefined:obs.cuts[b],declarations:live.path?.map(id=>all.display[id])}});
}
