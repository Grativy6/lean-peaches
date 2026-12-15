// Optional check using Playwright and its Chromium, or set BROWSER_EXE.
const {chromium} = require("playwright");
const fs = require("node:fs"), path = require("node:path");
const {pathToFileURL} = require("node:url");
const assert = require("node:assert/strict");
function pages(dir) {
  const result = [];
  for(const f of fs.readdirSync(dir,{withFileTypes:true})){
    const p = path.join(dir,f.name);
    if(f.isDirectory())result.push(...pages(p));
    else if(f.name.endsWith(".html"))result.push(p);
  }
  return result;
}
(async()=>{
  const browser = await chromium.launch({executablePath:process.env.BROWSER_EXE || undefined,headless:true});
  try {
    const inventory = ["a","b"].flatMap(s=>pages(path.join(__dirname,s)));
    assert.equal(inventory.length,19);
    for(const width of [320,1000]){
      const page = await browser.newPage({viewport:{width,height:880},offline:true});
      const errors = [];
      page.on("pageerror", e=>errors.push(String(e)));
      page.on("request", req=>{if(/^https?:/.test(req.url()))errors.push(req.url())});
      for(const f of inventory){
        const key = path.relative(__dirname,f).replaceAll("\\","/");
        await page.goto(pathToFileURL(f).href);
        await page.waitForFunction(()=>document.readyState==="complete");
        assert.ok(await page.title());
        if(key==="a/index.html"){
          await page.locator("#tie").click();
          assert.match(await page.locator("#status").innerText(),/stop still fits/);
          await page.locator("#above").click();
          assert.match(await page.locator("#status").innerText(),/rule out/);
        } else if(key==="b/morning/index.html"){
          await page.locator('[data-set="six"]').click();
          assert.match(await page.locator("#readout").textContent(),/6 of 6/);
          await page.locator('[data-set="five"]').click();
          assert.match(await page.locator("#readout").textContent(),/of 5/);
        } else {
          const control=page.locator('button:visible:enabled').last();
          if(await control.count())await control.click({timeout:4000});
        }
        const delta=await page.evaluate(()=>document.documentElement.scrollWidth-innerWidth);
        console.log(key,width,"overflow",delta);
        assert.deepEqual(errors,[],key+" script errors or remote requests");
        assert.ok(delta<=1,key+" page overflow");
      }
      await page.close();
    }
  } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
