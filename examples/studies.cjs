// From the root, node examples/studies.cjs with Chrome and Playwright installed.
const assert=require('node:assert/strict');
const path=require('node:path');
const {pathToFileURL}=require('node:url');
const {chromium}=require('playwright');
const local=s=>pathToFileURL(path.join(__dirname,s)).href;
const expected={icosahedron:[12,30,20],dodecahedron:[20,30,12],cube:[8,12,6],tetrahedron:[4,6,4],octahedron:[6,12,8]};
const cues=[[25,23],[25,23,17,11],[379,381],[25,23,17,11]];
(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true});
 try{
  const context=await browser.newContext({offline:true});
  const errors=[];
  let visited=0;
  context.on('request',r=>{if(!/^(file|data|blob):/.test(r.url()))errors.push(r.url())});
  context.on('requestfailed',r=>{if(!r.url().endsWith('.mp3'))errors.push(r.url())});
  const p=await context.newPage();
  p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(6000);
  const get=id=>p.locator('#'+id).textContent();
  const click=id=>p.locator('#'+id).click();
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true,p.url());
  const shot=async name=>{if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,name+'.png'),fullPage:true})};
  for(const width of [320,390,768,1240]){
    await p.setViewportSize({width,height:840});
    await p.goto(local('index.html'));await fit();
    assert.equal(await p.locator('a.card').count(),30);
    const allLinks=await p.locator('a.card').evaluateAll(cards=>cards.map(c=>c.getAttribute('href')));
    assert.equal(new Set(allLinks).size,30);
    for(const dest of ['divide-by-zero/index.html','handoff/index.html','handoff/diagonal.html','arrows/edge/index.html',
          'arrows/center/index.html','arrows/equal/index.html','arrows/seven/index.html']){
      await p.locator('a.card[href="'+dest+'"]').click();
      assert.equal(p.url(),local(dest));await fit();
      if(dest.endsWith('diagonal.html')){
        await p.click('button[data-n="17"]');
        assert.equal(await get('batches'),'45');
        assert.equal(await get('bits'),'6');
        assert.equal(await p.locator('#canvas .dot').count(),45);
        const before=await get('point');
        await p.click('#next');assert.notEqual(await get('point'),before);
      }
      await p.goto(local('index.html'));
    }
    for(const dest of ['resume','chair','chorus','prime-music','solids']){
      await p.locator('a[href="'+dest+'/index.html"]').click();
      assert.equal(p.url(),local(dest+'/index.html'));await fit();
      if(dest==='solids'){
        for(const [name,[v,e,f]] of Object.entries(expected)){
          await p.locator('[data-key="'+name+'"]').click();
          assert.equal(await p.locator('#plot polygon').count(),f);
          assert.equal(await p.locator('#plot path').count(),e);
          assert.equal(await p.locator('#plot [data-index]').count(),v);
          assert.equal(await p.locator('#pattern option').count(),v);
          assert.match(await get('meter'),/all equal/);
          if(width===1240){
            for(let i=0;i<v;i++){
              await p.selectOption('#pattern',String(i));
              visited++;
              const checked=await p.locator('.seat.no b').allTextContents();
              assert.equal(checked.join(' '),await p.locator('#pattern option:checked').textContent());
              assert.equal(await p.locator('.status').textContent(),'HOLD');
            }
          }
          await p.locator('#gain').press('Home');
          assert.equal((await get('meter')).includes('all equal'),!['icosahedron','dodecahedron'].includes(name));
          await click('gold');await fit();
        }
        await p.locator('[data-key="tetrahedron"]').click();
        await p.selectOption('#pattern','0');
        for(const name of ['tetrahedron','cube','dodecahedron']){
          await p.locator('[data-key="'+name+'"]').click();
          assert.equal(await p.locator('#pattern option:checked').textContent(),'A E I');
        }
        const orig=await p.locator('#plot').innerHTML();
        await p.locator('#angle').press('End');
        assert.notEqual(await p.locator('#plot').innerHTML(),orig);
        await click('home');assert.equal(await p.locator('#plot').innerHTML(),orig);
        if(width===390||width===1240)await shot('solid-'+width);
      }
      if(dest==='prime-music'){
        await p.waitForFunction(()=>document.getElementById('song').duration>36);
        for(let i=0;i<4;i++){
          await p.locator('#segments button').nth(i).click();
          const changes=await p.locator('.change').evaluateAll(nodes=>nodes
            .sort((a,b)=>a.dataset.layer-b.dataset.layer).map(n=>+n.dataset.n));
          assert.deepEqual(changes,cues[i]);await fit();
        }
        await p.locator('#segments button').nth(1).click();
        await p.locator('.beat[data-tick="36"]').click();
        assert.match(await get('read'),/17 → 7 → 4 → 2/);
        assert.ok(Math.abs(await p.locator('audio').evaluate(a=>a.currentTime)-11)<.02);
        if(width===390||width===1240)await shot('music-'+width);
        await p.locator('audio').evaluate(async a=>{a.muted=true;await a.play()});
        await p.waitForFunction(()=>document.getElementById('song').currentTime>11.4);
        await p.locator('audio').evaluate(a=>a.pause());
        assert.notEqual(await p.locator('.beat[aria-pressed=true]').getAttribute('data-tick'),'36');
      }
      await p.locator('a[href="../index.html"]').first().click();
      await p.waitForURL(local('index.html'));
    }
    console.log(width,'px. Gallery, twelve routes, score, five solids, nested A E I, dial and playback passed.');
  }
  assert.deepEqual(errors,[]);
  assert.equal(visited, Object.values(expected).reduce((n,row)=>n+row[0],0));
  console.log(visited, 'vertex selections matched their No sets. No external requests or script errors.');
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
