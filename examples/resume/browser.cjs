// Offline test of the local study, optionally using a supplied local checker.
const {chromium}=require("playwright");
const {pathToFileURL}=require("node:url");
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const url=name=>pathToFileURL(path.resolve(__dirname,name)).href;
(async()=>{
const b=await chromium.launch({channel:"chrome",headless:true});
try{
 const ctx=await b.newContext({offline:true,acceptDownloads:true});
 const p=await ctx.newPage(),reader=process.argv[2]?await ctx.newPage():null;
 const errors=[],net=[];
 ctx.on("request",r=>{if(!/^(file|blob|data):/.test(r.url()))net.push(r.url())});
 for(const t of [p,reader].filter(Boolean)){t.setDefaultTimeout(3400);t.on("pageerror",e=>errors.push(e.message))}
 await p.goto(url("index.html"));
 if(reader) await reader.goto(pathToFileURL(path.resolve(process.argv[2])).href);
 const read=x=>p.locator(x).innerText();
 const click=x=>p.locator(x).click();
 const go=name=>click('[data-view="'+name+'"]');
 const shot=async(name,w)=>{
   await p.setViewportSize({width:w,height:920});
   assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth),w);
   if(process.env.PREVIEW_DIR && name){
     const target=path.join(process.env.PREVIEW_DIR,name+".png");
     const buffer=await p.screenshot({fullPage:true});
     if(!fs.existsSync(target))fs.writeFileSync(target,buffer,{flag:"wx"});
   }
 };
 assert.equal(await read("#aStrip"),await read("#bStrip"));
 await click("#markers");assert.equal(await p.locator(".beat.echo").count(),1);
 assert.equal(await read("#aTag"),"Position 30");assert.equal(await read("#bTag"),"Position 29");
 await click("#step");assert.equal(await read("#aTag"),"Position 31");assert.equal(await read("#bTag"),"Position 30");
 await shot("four",1120);await shot(null,320);
 await go("clock");
 for(const bits of [0,1,2,3,4]){
   await p.locator("#bits").press("Home");
   for(let j=0;j<bits;j++)await p.locator("#bits").press("ArrowRight");
   await p.locator("#advance").press("Home");
   for(let c=1;c<=14;c++){
      if(c!==1)await p.locator("#advance").press("ArrowRight");
      assert.equal(await p.locator(".token.done").count(),Number((2**bits)*c>=14));
   }
 }
 await click('[data-preset="7,1"]');
 assert.deepEqual(await p.locator(".token").allTextContents(),["17","24","→ 31"]);
 await shot("seven",390);await shot(null,320);
 await go("link");
 for(const [stage,expected] of [["before",["Open","Open"]],["after",["No","Yes"]]]){
   if(stage==="after")await click("#news");
   assert.deepEqual(await p.locator(".word").allTextContents(),expected);
   for(const side of ["left","right"]){
     const wait=p.waitForEvent("download");await p.getByRole("button",{name:"Save "+side+" receipt"}).click();
     const file=await wait, name=side+"-"+stage+".json";assert.equal(file.suggestedFilename(),name);
     const buffer=fs.readFileSync(await file.path());
     assert.deepEqual(JSON.parse(buffer),JSON.parse(fs.readFileSync(path.join(__dirname,"examples",name))));
     if(!reader)continue;
     await reader.click("#open");
     await reader.setInputFiles("#file",{name,mimeType:"application/json",buffer});
     await reader.waitForFunction(()=>document.getElementById("paste").value.length>100);
     await reader.click("#replay");
     assert.match(await reader.innerText("#verified"),/matches/);
   }
 }
 await shot(null,320);await shot("same-news",1060);
 assert.deepEqual(errors,[]);assert.deepEqual(net,[]);
 console.log("PASS identical lists, markers, split and 70 checkpoint settings.");
 console.log("PASS four exports against the four reference receipts.",reader?"Replayed in supplied checker.":"");
 console.log("PASS 320, 390 and desktop widths. Network disabled. No external requests or browser errors.");
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
