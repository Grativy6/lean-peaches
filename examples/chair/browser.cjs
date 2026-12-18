const {chromium}=require("playwright");
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {pathToFileURL}=require("node:url");
(async()=>{
 const browser=await chromium.launch({channel:"chrome",headless:true});
 const filename=name=>path.join(__dirname,name);
 const url=pathToFileURL(filename("index.html")).href;
 const rows=JSON.parse(fs.readFileSync(filename("cases.json")));
 try {
  const context=await browser.newContext({acceptDownloads:true,offline:true});
  let p=await context.newPage();p.setDefaultTimeout(5000);
  const errors=[],network=[];
  p.on("pageerror",e=>errors.push(e.message));
  p.on("request",r=>{if(!/^(file|blob|data):/.test(r.url()))network.push(r.url())});
  await p.goto(url);
  const click=id=>p.click("#"+id);
  const select=(id,v)=>p.selectOption("#"+id,v);
  const status=id=>p.locator("#"+id).getAttribute("data-status");
  const capture=async(width,name)=>{
    await p.setViewportSize({width,height:905});
    assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth),width);
    if(process.argv.includes("--pictures") && name && !fs.existsSync(filename(name+".png")))await p.screenshot({path:filename(name+".png"),fullPage:true});
  };
  const receipt=async(id,expected)=>{
    // Keep the bulk test below Chrome's rapid-download rate limit.
    await new Promise(resolve=>setTimeout(resolve,160));
    const pending=p.waitForEvent("download");await p.locator("#"+id+" button").click();
    const d=await pending;
    assert.equal(d.suggestedFilename(),"public-receipt.json");
    const body=fs.readFileSync(await d.path(),"utf8");
    const v=JSON.parse(body);
    assert.deepEqual(Object.keys(v).sort(),["lost","revision","scope","status"]);
    assert.deepEqual(v,expected);
    return body;
  };
  await capture(1160,"chairs");
  const init=await receipt("publicBox",rows[16].initial);
  for(let i=0;i<17;i++){
    await p.locator(".chair").nth(i).click();
    assert.equal(await receipt("publicBox",rows[i].initial),init);
  }
  await click("else");assert.equal(await status("publicBox"),"hold");
  await click("owner");assert.equal(await status("publicBox"),"ready");
  await select("what","claimsOther");await select("actor","0");
  await receipt("publicBox",rows[16].byActor[0].claimsOther);
  for(const key of ["otherScope","unauthenticated","replay","oldReceipt"]){
    await select("what",key);await receipt("publicBox",rows[16][key]);
  }
  await select("what","fromReadyToNo");await receipt("publicBox",rows[16].byActor[0].fromReadyToNo);
  await select("what","dropAnotherRow");
  await receipt("publicBox",rows[16].byActor[0].dropAnotherRow);
  await select("actor","16");await receipt("publicBox",rows[16].byActor[16].dropAnotherRow);
  for(const width of [900,610,390,320])await capture(width,width===390?"phone":null);
  // The second experiment should also work when opened on its own.
  await p.close();
  p=await context.newPage();p.setDefaultTimeout(5000);
  p.on("pageerror",e=>errors.push(e.message));
  p.on("request",r=>{if(!/^(file|blob|data):/.test(r.url()))network.push(r.url())});
  await p.goto(url);await capture(320);await click("secondTab");
  for(const [mode,a,b] of [["intact","reaffirmed","lifted"],["gap","missingNo","missingYes"],["yes","silentYes","lifted"],
      ["no","reaffirmed","silentNo"],["lost","lostPacket","lostPacket"],["renew","renewed","renewed"]]){
    await select("mode",mode);
    const aFile=await receipt("noBox",rows[16][a]);
    const bFile=await receipt("yesBox",rows[16][b]);
    assert.equal(aFile===bFile,mode!=="intact");
  }
  await click("drop");assert.equal(await status("noBox"),"unknown");
  await click("bad");assert.equal(await status("noBox"),"ready");
  await capture(320);await capture(1060,"fork");
  await click("repair");assert.equal(await status("noBox"),"hold");
  await click("firstTab");
  const phone=await browser.newPage({offline:true,hasTouch:true,viewport:{width:320,height:760}});
  await phone.goto(url);assert.equal(await phone.locator(".chair").count(),17);
  assert.ok(await phone.locator(".chair").evaluateAll(xs=>xs.every(x=>x.offsetWidth>=44&&x.offsetHeight>=44)));
  await phone.locator(".chair").nth(6).tap();await phone.locator("#owner").tap();
  assert.equal(await phone.locator("#publicBox").getAttribute("data-status"),"ready");
  assert.deepEqual(errors,[]);assert.deepEqual(network,[]);
  console.log("PASS all 17 initial receipt downloads are byte-identical with four fields only.");
  console.log("PASS private actions, old receipts, alternate scope, missing records and all six handoff comparisons.");
  console.log("PASS offline desktop, mobile and touch tests. No external requests observed.");
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
