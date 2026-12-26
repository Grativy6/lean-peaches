"use strict";
const $=key=>document.getElementById(key);
const add=(p,tag,text="",style="")=>{
 const n=document.createElement(tag);n.className=style;n.textContent=text;p.append(n);return n
};
function link(p,path,label,style){
 const a=add(p,"a",label,style);a.href=path;return a
}
const pad=(x,n=2)=>String(x).padStart(n,"0");
const code=r=>"B"+pad(r.number),dir=r=>"../"+r.folder+"/";
const {baskets,guides}=window.BASKETS;
const norm=x=>x.normalize("NFD").replace(/[\u0300-\u036f]/g,"").toLowerCase().trim();
const input=$("q"),topic=$("series"),tool=$("tool");
guides.forEach(([title],i)=>topic.append(new Option(pad(i+1)+" · "+title,i+1)));
for(const [n,label,question] of [[1,"Check a claim","Do two reports prove two tests ran?"],[18,"Combine approvals","Can both promises hold at once?"],[43,"Review an edit","Same approval count. Did any decision change?"]]){
 const item=baskets.find(x=>x.number===n);
 const a=link($("starts"),dir(item)+"index.html","");
 add(a,"span",code(item)+"   /   "+label,"label");
 add(a,"h3",question);add(a,"b","Try the example   ↗")
}
function showLaw(details,r,a,hit){
 const row=add(details,"div");
 const name=add(row,"code");add(name,hit?"mark":"span",r.module+"."+a.name);
 ["lean","rocq","common"].forEach((key,i)=>{
    const href="https://github.com/Grativy6/lean-peaches/blob/"+r.revision+"/examples/"+r.folder+"/"+r.paths[i]+"#L"+a[key];
    link(row,href,["Lean","Rocq","Terms"][i]+" L"+a[key])
 })
}
let matches=[];
function render(row,hits,reference){
 const item=add($("list"),"article");
 const root=dir(row),meta=add(item,"div","","row");
 add(meta,"span",code(row)+" · "+guides[row.topic-1][0],"label");
 add(meta,"span",row.module,"module");
 if(reference)add(item,"small","Mention in the study · no matching local law","mention");
 add(item,"h3",row.title);add(item,"p",row.question);
 const links=add(item,"div","","links");
 link(links,root+"index.html","Open  ↗","go");link(links,root+"README.md","Study");
 link(links,root+"MAP.md","Proof map");
 link(links,"../../peachedex/index.html#peach/"+row.id,"#"+row.id);
 if(row.receipt)link(links,root+"certify.py","Reader");
 const why=add(item,"details");
 add(why,"summary","What does this settle?");
 add(why,"p",row.result);add(why,"p",row.scope);
 const d=add(item,"details");
 add(d,"summary",hits.length?hits.length+" matching "+(hits.length===1?"law":"laws"):row.laws.length+" shared laws");
 d.open=hits.length>0;
 const local=add(d,"div","","links");
 row.paths.forEach((p,i)=>link(local,root+p,["Local Lean","Local Rocq","Common terms"][i]));
 for(let a of (hits.length?hits:row.laws))showLaw(d,row,a,hits.length>0)
}
function search(){
 const s=norm(input.value),words=s.split(/\s+/).filter(Boolean),key=/^(?:b|basket\s*)(\d+)$/.exec(s),peach=/^#(\d+)$/.exec(s);
 const filters=new URLSearchParams();
 if(input.value)filters.set("q",input.value);
 if(topic.value)filters.set("topic",topic.value);
 if(tool.value)filters.set("tool",tool.value);
 try{history.replaceState(null,"",location.href.split("#")[0]+(filters.size?"#"+filters:""))}catch{}
 $("topic").replaceChildren();
 if(topic.value){
   const [title,prompt,href]=guides[+topic.value-1];
   link($("topic"),href,+topic.value===9?"Try the buyer exercise ↗":"Open "+title+" ↗");
   add($("topic"),"span",prompt)
 }
 $("list").replaceChildren();
 matches=[];let laws=0;const found=[];
 for(const r of baskets){
   if(topic.value&&+topic.value!==r.topic)continue;
   if(tool.value==="rust"&&!r.rust.length||tool.value==="receipt"&&!r.receipt)continue;
   const info=norm([r.module,r.title,r.question,r.result,r.action,r.scope,r.next,guides[r.topic-1][0],code(r)].join(" "));
   const hits=words.length&&!key&&!peach?r.laws.filter(a=>{
     const ref=norm([r.module+"."+a.name,r.module+"."+a.declaration].join(" "));
     return words.every(w=>ref.includes(w))&&words.some(w=>!norm(r.module).includes(w))
   }):[];
   if(key?r.number!==+key[1]:peach?r.id!==+peach[1]:!hits.length&&!words.every(w=>info.includes(w)))continue;
   found.push({r,hits})
 }
 const definitions=found.filter(row=>row.hits.length).length;
 for(const {r,hits} of found.sort((a,b)=>Number(!!b.hits.length)-Number(!!a.hits.length))){
   render(r,hits,definitions&&!hits.length);matches.push(r);laws+=definitions?hits.length:r.laws.length
 }
 const mentions=matches.length-definitions;
 $("total").textContent=definitions
    ? laws+" matching "+(laws===1?"law":"laws")+" in "+definitions+" "+(definitions===1?"study":"studies")+(mentions?" · "+mentions+" other "+(mentions===1?"mention":"mentions"):"")
    : matches.length+" "+(matches.length===1?"study":"studies")+" · "+laws+" "+(laws===1?"law":"laws");
 $("random").disabled=!matches.length;
 if(!matches.length)add($("list"),"p","Try a shorter name, clear the filters or enter a basket number such as B43.")
}
function fromLink(){
 const opts=new URLSearchParams(location.hash.slice(1));
 input.value=opts.get("q")||"";topic.value=opts.get("topic")||"";tool.value=opts.get("tool")||"";search()
}
$("reset").onclick=()=>{input.value=topic.value=tool.value="";search();input.focus()};
$("random").onclick=()=>{if(matches.length)location.assign(dir(matches[Math.floor(Math.random()*matches.length)])+"index.html")};
$("search").oninput=search;$("search").onsubmit=e=>{e.preventDefault();document.querySelector("#list .go")?.focus()};
window.addEventListener("hashchange",fromLink);fromLink();
