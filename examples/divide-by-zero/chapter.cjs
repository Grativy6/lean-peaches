// Check the chapter entrance and its links with the network disabled.
const assert = require('node:assert/strict');
const {chromium} = require('playwright');
const {pathToFileURL} = require('node:url');
const path = require('node:path');
const local = file => pathToFileURL(path.join(__dirname, file)).href;
async function run(){
  const browser = await chromium.launch({channel:'chrome',headless:true});
  try{
    const p = await browser.newPage({offline:true,reducedMotion:'reduce'});
    p.setDefaultTimeout(5500);
    const errors=[];
    p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())});
    p.on('requestfailed',r=>errors.push(r.url()));
    p.on('pageerror',e=>errors.push(e.message));
    const cases = {
      'cube.html':'#proof', 'cube.html#flight-111':'#flight',
      'cube.html#refund':'#appeal','cube.html#six':'#six',
      'triples.html':'#byAxis','square.html':'#slots','seam.html':'#seam'
    };
    const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),p.url());
    for(const width of [320,390,768,1260]){
      await p.setViewportSize({width,height:860});
      await p.goto(local('../index.html'));
      await p.click('a[href="divide-by-zero/index.html"]');
      assert.equal(p.url(),local('index.html'));
      assert.equal(await p.locator('a.card').count(),6);
      assert.equal(await p.locator('img').evaluate(i=>i.naturalWidth),1080);
      for(const [d,q,r] of [[0,0,17],[17,1,0],[18,0,17],[999,0,17]]){
        await p.getByRole('button',{name:String(d),exact:true}).click();
        assert.equal(await p.locator('#quot').textContent(),String(q));
        assert.equal(await p.locator('#rem').textContent(),String(r));
        assert.equal(await p.locator('#sum').textContent(),q+' × '+d+' + '+r+' = 17');
        await fit();
      }
      for(const [route,selector] of Object.entries(cases)){
        const [file,hash]=route.split('#');
        await p.locator('a[href="'+route+'"]').first().click();
        await p.waitForURL(local(file)+(hash?'#'+hash:''));
        await p.locator(selector).waitFor({state:'visible'});
        await fit();
        await p.locator('a[href="index.html"]').first().click();
        await p.waitForURL(local('index.html'));
      }
      console.log(width,'px. Ticket, illustration, seven entry routes and return links passed.');
    }
    assert.deepEqual(errors,[]);
  }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1});
