// Offline check. Requires Playwright and an installed Chrome browser.
const assert=require("node:assert/strict");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {chromium}=require(process.env.PW_MODULE||"playwright");
const url=pathToFileURL(path.resolve(__dirname,"../index.html")).href;
(async()=>{
  const browser=await chromium.launch({channel:"chrome",headless:true});
  try{
    for(const width of [320,390,720,1080]){
      const page=await browser.newPage({viewport:{width,height:960},hasTouch:width<500});
      const errors=[];
      page.on("pageerror",e=>errors.push(e.message));
      page.on("request",r=>{if(!r.url().startsWith("file:"))errors.push(r.url())});
      const fit=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false);
      const get=id=>page.locator("#"+id).textContent();
      const click=id=>page.locator("#"+id).click();
      const panel=async id=>{
        await page.locator('[data-to="'+id+'"]').click();
        assert.ok(await page.locator("#"+id).isVisible());
        await fit();
      };
      const set=async(id,n)=>page.locator("#"+id).evaluate((input,v)=>{
        input.value=v;
        input.dispatchEvent(new Event("input"));
      },n);
      const snap=async name=>{
        if(process.env.SCREEN_DIR&&[390,1080].includes(width))
          await page.screenshot({path:path.join(process.env.SCREEN_DIR,name+"-"+width+".png"),fullPage:true});
      };
      await page.goto(url);
      await fit();
      assert.equal(await get("base"),"0.00371182018878");
      assert.equal(await get("base"),await get("rival"));
      await page.locator("#places").press("ArrowRight");
      assert.equal(await get("base"),"0.003711820188780");
      assert.equal(await get("rival"),"0.003711820188781");
      await snap("prime");
      for(const stop of ["square","next"]){
        await click(stop);
        for(let n=12;n<=18;n++){
          await set("places",n);
          assert.equal(await get("bill"),stop==="square"||n<15?"1 bit":"0 bits");
          assert.equal((await get("base")).length,n+2);
          await fit();
        }
      }
      await page.locator("summary").first().click();
      for(const n of [0,9,10,12]){
        await set("err",n);
        assert.equal(await page.locator("#strip .on").count(),n<10?1:3);
      }
      await panel("arrows");
      await snap("arrows");
      for(const [id,pair] of [["third",48],["whole",16]]){
        await click(id);
        assert.equal(await get("joint"),String(pair));
        const bad=await page.evaluate(third=>{
          let failures=0;
          const at=id=>document.getElementById(id);
          for(let u=0;u<36;u++)for(let v=0;v<12;v++){
            at("u").value=u;
            at("v").value=v;
            at("v").dispatchEvent(new Event("input"));
            let b=1;
            while(b<=36&&((3*u+(third?1:3)*v)*b%36||3*v*b%36))b++;
            if(b!==Number(at("single").textContent)) failures++;
          }
          return failures;
        },id==="third");
        assert.equal(bad,0);
        await fit();
      }
      await panel("sum");
      await set("power",8);
      assert.equal(await get("signed"),"0");
      await click("plus");
      assert.equal(await get("signed"),"200,000,000");
      await fit();
      await snap("sum");
      await panel("clocks");
      for(const [id,result] of [["runTime","0"],["runStage","1"],["diagonal","1"]]){
        await click(id);
        assert.equal(await get("clocksign"),result);
        assert.equal(await page.locator("#clockgrid .sel").textContent(),result);
      }
      await snap("clocks");
      await panel("totals");
      assert.equal(await get("diff"),"17");
      await click("caps");
      for(let i=-30;i<=40;i++){
        await set("offset",i);
        const c=Number((await get("shared")).split(" ").pop());
        assert.ok(4*i+c<=42&&3*i+c<=25);
      }
      await click("exact");
      assert.equal(await get("diff"),"17");
      assert.ok(await page.locator("#offset").isDisabled());
      await snap("totals");
      await panel("prime");
      assert.deepEqual(errors,[]);
      console.log(width,"px. Five panels, 14 roundings, both grid moves, 71 offsets. No external requests.");
      await page.close();
    }
  } finally { await browser.close() }
})().catch(e=>{console.error(e);process.exitCode=1});
