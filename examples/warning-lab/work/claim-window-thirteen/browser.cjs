'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const rows=require('./explored.json')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true,viewport:{width:1120,height:935}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const clean=s=>s.replaceAll(',','')
  const text=sel=>p.locator(sel).textContent()
  assert.equal(await text('#a'),'??00000000000')
  assert.equal(await text('#b'),'??00000000000')
  assert.equal(await text('#remaining'),'2 of 171 still match')
  const dir=process.argv[3]
  if(dir)await p.screenshot({path:path.join(dir,'opening.png')})
  await p.click('#reveal')
  assert.equal(await text('#a'),'?000000000000')
  assert.equal(await text('#b'),'?100000000000')
  assert.equal(await text('#v5147'),'Reads 2,048')
  assert.equal(await text('#remaining'),'1 of 171 still matches')
  await p.click('#reset')
  await p.locator('#bits').press('ArrowRight')
  assert.equal(await p.inputValue('#bits'),'12')
  await p.click('a[href="#proof"]')
  assert(await p.locator('#proof p').first().isVisible())
  await p.click('#proof summary')
  const trail=rows.find(r=>r.k===13).trail
  for(let i=0;i<trail.length;i++){
    await p.locator('#bars button').nth(i).click()
    assert.equal(await p.inputValue('#bits'),String(i))
    assert.equal(Number((await text('#remaining')).split(' ')[0]),trail[i])
    assert.equal(await p.locator('#lab #b .off').count(),13-i)
  }
  console.log('PASS every bit depth, keyboard, matching eleven-bit counts and the twelfth bit')
  for(const r of rows){
    await p.locator('#choices button[value="'+r.k+'"]').click()
    await p.waitForFunction(k=>document.querySelector('#scope').textContent.startsWith(k+' allowed swaps'),r.k)
    assert.equal(clean(await text('#bound')),r.bound)
    assert.equal(clean(await text('#num')),String(r.rows))
    assert.equal(await text('#hits'),r.hits.join(' and ')+' runs')
    assert.equal((await text('#scope')).includes('Computed example'),r.k>27)
  }
  console.log('PASS 20 browser calculations, matching counts and all hits compared with Python')
  await p.click('#choices button[value="3"]')
  await p.click('#choices button[value="13"]')
  await p.waitForFunction(()=>document.querySelector('#hits').textContent==='27 runs')
  await p.click('#reveal')
  for(const width of [1120,820,768,390,320]){
    await p.setViewportSize({width,height:855})
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    if(dir&&width===390){
      await p.locator('#precision').evaluate(el=>el.scrollIntoView())
      await p.screenshot({path:path.join(dir,'phone.png')})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS five sizes, switching limits, no page errors or network calls')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
