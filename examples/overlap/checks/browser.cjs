// Run with Chrome and Playwright. PW_MODULE may point to a local installation.
const {chromium} = require(process.env.PW_MODULE || "playwright");
const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const path = require("node:path");
const root = path.resolve(__dirname, "..");
(async () => {
  const browser = await chromium.launch({channel:"chrome",headless:true});
  try {
    for (const width of [320,390,720,1080]) {
      const page = await browser.newPage({viewport:{width,height:900},hasTouch:width<500,offline:true});
      const errors = [];
      page.on("pageerror", e => errors.push(e.message));
      page.on("request", r => {if(!r.url().startsWith("file:")) errors.push(r.url())});
      const fit = async () => assert.equal(await page.evaluate(
        () => document.documentElement.scrollWidth > innerWidth),false);
      await page.goto(pathToFileURL(path.resolve(root,"../index.html")).href);
      await fit();
      await page.locator('a[href="overlap/index.html"]').click();
      await page.waitForURL(pathToFileURL(path.join(root,"index.html")).href);
      const get = id => page.locator("#"+id).textContent();
      const click = id => page.locator("#"+id).click();
      const set = (id,n) => page.locator("#"+id).evaluate((e,v)=>{
        e.value=v; e.dispatchEvent(new Event("input",{bubbles:true}));
      },n);
      await fit();
      assert.equal(await get("jointBits"),"4 bits");
      assert.equal(await get("splitBits"),"30 bits");
      assert.equal(await get("rj"),"0100");
      const a = await get("ra"), b = await get("rb");
      await click("shift");
      assert.notEqual(await get("ra"),a);
      assert.notEqual(await get("rb"),b);
      assert.equal(await get("rj"),"0100");
      await page.locator("#k").press("ArrowRight");
      assert.equal(await get("countBoth"),"5");
      assert.equal(await get("rj"),"0101");
      await click("sixteen");
      assert.equal(await get("rj"),"0");
      assert.equal(await get("splitBits"),"10 bits");
      await set("k",16);
      assert.equal(await get("rj"),"1");
      await click("full");
      assert.equal(await get("splitBits"),"0 bits");
      assert.ok(await page.locator("#k").isDisabled());
      await click("eight");
      await set("n",32); await set("r",16); await set("s",16); await set("k",0);
      assert.equal(await get("jointBits"),"5 bits");
      assert.equal(await get("splitBits"),"60 bits");
      await page.getByText("How do the binary messages work?").click();
      await fit();
      await set("n",1);
      assert.equal(await get("countBoth"),"1");
      assert.equal(await get("jointBits"),"0 bits");
      await set("s",0);
      assert.equal(await get("countBoth"),"0");
      await click("eight");
      assert.equal(await get("countBoth"),"4");
      await fit();
      assert.deepEqual(errors, []);
      if (process.env.PREVIEW_DIR) await page.screenshot({
        path:path.join(process.env.PREVIEW_DIR,"overlap-"+width+".png"),fullPage:true});
      await page.close();
      console.log(width+" px. Gallery, keyboard, shifts, presets, endpoints and offline check passed.");
    }
  } finally { await browser.close(); }
})().catch(e=>{console.error(e);process.exitCode=1});
