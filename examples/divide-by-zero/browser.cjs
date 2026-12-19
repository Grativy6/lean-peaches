// Run with Node, Playwright and Chrome. Never reads or writes the system clipboard.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
const {pathToFileURL} = require('node:url');
const pageUrl = pathToFileURL(path.resolve(process.argv[2] || path.join(__dirname,'cube.html'))).href;
const bin = i => i.toString(2).padStart(3,'0');
async function go(){
  const browser=await chromium.launch({channel:'chrome',headless:true});
  try{
    const errors=[];
    const ctx=await browser.newContext({offline:true,reducedMotion:'reduce'});
    ctx.on('request',r=>{if(!/^(file|blob|data):/.test(r.url()))errors.push(r.url())});
    await ctx.addInitScript(()=>{
      Object.defineProperty(navigator,'clipboard',{value:{
        writeText:async s=>{if(window.deny)throw new Error('simulated refusal');window.snippet=s}
      }});
    });
    const p=await ctx.newPage();
    p.on('pageerror',e=>errors.push(e.message));
    p.setDefaultTimeout(4500);
    const click=selector=>p.locator(selector).click();
    const get=id=>p.locator('#'+id).textContent();
    const jump=i=>click('[data-index="'+i+'"]');
    const fit=async()=>assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    const shot=async key=>{
      if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,key+'.png'),fullPage:true});
    };
    const copy=async(name,button)=>{
      await p.evaluate(()=>{window.snippet=''});
      await click(button);
      const text=await p.evaluate(()=>window.snippet);
      assert.match(text,/^namespace /);
      if(process.env.COPY_DIR)fs.writeFileSync(path.join(process.env.COPY_DIR,name+'.lean'),text);
    };
    for(const width of [320,390,768,1260]){
      await p.setViewportSize({width,height:900});
      await p.goto(pageUrl);
      const data=await p.evaluate(()=>JSON.parse(document.querySelector('#evidence').textContent));
      assert.equal(await get('pairnum'),'42');
      assert.equal(await get('theorem'),'Cube.PQ');
      assert.equal(await p.locator('.v').count(),8);
      assert.equal(await p.locator('.wire').count(),12);
      await fit();
      if(width===1260||width===390)await shot('cube-'+width);
      await click('#forty');assert.equal(await get('pairnum'),'21');
      await click('#forty');assert.equal(await get('pairnum'),'42');
      const sliderTop=await p.locator('#pair').evaluate(node=>node.getBoundingClientRect().top+scrollY);
      for(let i=0;i<8;i++){
        await jump(i);
        const item=data.corners[i];
        assert.equal(await get('proof'),item.proof);
        assert.equal(await get('report'),item.report);
        assert.equal(await get('theorem'),'Cube.'+item.name);
        assert.equal(await get('pairnum'),String(i*8+7-i));
        assert.equal(await p.locator('.v[aria-pressed="true"]').textContent(),bin(i));
        assert.equal(await p.locator('.v.compare').textContent(),bin(7-i));
        assert.equal(await p.locator('.axis[aria-pressed="true"]').count(),bin(i).split('1').length-1);
        await fit();
        if(width===1260)await copy('Corner'+i,'#copy');
      }
      await click('#flip');assert.equal(await get('theorem'),'Cube.bare');
      for(const mask of [4,2,1]){
        await click('[data-bit="'+mask+'"]');
        assert.equal(await get('theorem'),'Cube.'+data.corners[mask].name);
        await click('[data-bit="'+mask+'"]');
      }
      await p.locator('.v').first().press('ArrowUp');
      assert.equal(await get('theorem'),'Cube.Q');
      await p.locator('.v:focus').press('PageUp');
      assert.equal(await get('theorem'),'Cube.CQ');
      const visited=await p.evaluate(()=>{
        const by=id=>document.getElementById(id);
        const result=[];
        for(let i=0;i<64;i++){
          by('pair').value=i;
          by('pair').dispatchEvent(new Event('input'));
          result.push([by('test').textContent,by('verdict').textContent,
            by('partA').textContent,by('partB').textContent,
            by('pair').getBoundingClientRect().top+scrollY,document.body.scrollWidth]);
        }
        return result;
      });
      visited.forEach(([proof,report,a,b,y,w],i)=>{
        assert.equal(proof,data.pairs[i].proof);
        assert.equal(report,data.pairs[i].report);
        assert.equal(a+b,i.toString(2).padStart(6,'0'));
        assert(Math.abs(y-sliderTop)<2,'Slider shifted on pair '+i+' at width '+width);
        assert(w<=width);
      });
      await click('#fly');await fit();
      assert.equal(await get('test'),data.controls.same_proof.proof);
      assert.equal(await get('scenic'),data.controls.scenic_route.proof);
      assert.equal(await get('scenicLog'),data.controls.scenic_route.report);
      assert.equal(await get('theorem'),'Cube.PCQ');
      if(width===1260)await copy('Flight','#copyFlight');
      await click('#refund');assert.equal(await get('test'),data.controls.no_refunds.proof);
      await click('[data-mode="any_two"]');assert.equal(await get('verdict'),data.controls.any_two.report);
      await click('[data-mode="flight"]');await jump(3);assert.equal(await get('theorem'),'Cube.CQ');
      assert(await p.locator('#flight').isHidden());
      await p.evaluate(()=>{window.deny=true});await click('#copy');
      assert((await p.locator('#manual').inputValue()).includes('theorem Q '));
      await fit();
      console.log(width,'px. Eight proofs, 64 comparisons, flight, refund, fallback and keyboard passed.');
    }
    await p.goto('about:blank');
    await p.goto(pageUrl+'#flight-111');
    assert(await p.locator('#flight').isVisible());
    assert.deepEqual(errors,[]);
    console.log('The flight link works. No external requests or script errors.');
  }finally{await browser.close()}
}
go().catch(e=>{console.error(e);process.exitCode=1});
