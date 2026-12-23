'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const dir=process.argv[3],p=await browser.newPage({offline:true,viewport:{width:1140,height:955}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  assert.equal(await text('#num'),'1 start at 32')
  assert.match(await text('#address'),/375,391,542/)
  await shot('desk')
  await p.click('[data-n="33"]')
  assert.match(await text('#status'),/Digit 33 is zero/)
  assert.equal(await text('#num'),'0 starts at 33')
  for(let k of [0,2]){
    await p.click('[data-idx="'+k+'"]')
    assert.equal(await text('#hit'),k===0?'37 runs':'41 runs')
    for(let j of [0,1]){
      await p.click('[data-j="'+j+'"]')
      const w=[30,26,32,27][k+j]
      for(let n of [1,w,w+1,64]){
        await p.locator('#width').evaluate((el,v)=>{el.value=v;el.dispatchEvent(new Event("input"))},n)
        assert.equal(await p.locator('#digits b.yes').count(),Math.min(w,n))
        assert.equal(await p.locator('#digits b.no').count(),Number(n>w))
        if(n>w)assert.equal(await text('#digits b.no'),'0')
        if(n===64)assert.equal(await text('#num'),'0 starts at 64')
      }
      if(k===0&&j===1){
        const s=await text('#address')
        await p.click('#next');assert.notEqual(s,await text('#address'))
      }
      await fit()
    }
  }
  await p.click('#reset')
  await p.setViewportSize({width:390,height:844})
  await p.click('[data-n="33"]')
  await fit(); await shot('phone')
  assert.equal(await p.locator('#signs span').count(),20)
  console.log('PASS four words, two tied starts, 16 length tests, 20 computed signs, offline, desktop and phone')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
