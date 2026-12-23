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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'checked-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()

  await shot('threshold')
  assert.equal(await text('#lev'),'3')
  assert.equal(await text('#ratio'),'≥ 64')
  assert.equal(await text('#exact'),String(1n<<2654n))
  for(const x of [1,3,4,16,17,63,64,137,999,1000,1024,3956,1000000]){
    await p.locator('#mult').fill(String(x))
    const level=1+Math.floor(Math.log2(x)/2)
    assert.equal(await text('#lev'),String(level))
    assert.equal(await text('#exact'),String(1n<<BigInt(1928+242*level)))
    await fit()
  }
  await p.locator('#examples button').nth(3).click()
  await p.click('#tryMotion')
  await shot('three')
  assert.equal(await text('#matchCount'),'3 starts fit')
  await p.click('#reveal')
  assert.match(await text('#moveText'),/22 × 92 = 2,024.*23 × 88 = 2,024/)
  await shot('one')
  const bands=[3,3,8,4,3]
  for(const [i,n] of bands.entries()){
    await p.selectOption('#band',String(i))
    assert.equal(await p.locator('#moves button').count(),n)
    for(let a=0;a<n;a++){
      await p.locator('#moves button').nth(a).click()
      assert.equal(await text('#matchCount'),'One start survives')
      const phrase=await text('#moveText')
      const [x,y,v,j,r,z,g]=phrase.replaceAll(',','').replace('−','-').match(/-?[0-9]+/g).map(Number)
      assert.equal(v,x*y);assert.equal(z,j*r);assert.equal(z-v,g)
    }
    await p.click('#reveal')
    assert.equal(await text('#matchCount'),n+' starts fit')
    await fit()
  }
  await p.click('#tabSieve')
  assert.equal(await text('#selectedWeight'),'1.0000')
  assert.equal(await text('#sieveRead'),'65 · Composite')
  await p.locator('#dots button').first().click()
  await p.keyboard.press('ArrowRight')
  assert.match(await text('#sieveRead'),/^66 /)
  const limits=[28,21,17,15,14]
  for(const [i,n] of limits.entries()){
    await p.locator('#sizes button').nth(i).click()
    assert.equal(await text('#limit'),'At most '+n+' primes')
    assert.equal(await p.locator('#dots .prime').count(),13)
    await p.click('#pick67')
    assert.equal(await text('#selectedWeight'),'1.0000')
    await p.click('#pick65')
    if(i)assert.notEqual(await text('#selectedWeight'),'1.0000')
    await fit()
  }
  await shot('sieve')
  for(const width of [960,805,768,390,320]){
    await p.setViewportSize({width,height:930})
    for(const id of ['Scale','Motion','Sieve']){
      await p.click('#tab'+id)
      if(id==='Motion')await p.selectOption('#band','0')
      await fit()
      if(width===390)await shot('mobile-'+id)
    }
  }
  console.log('PASS 13 multiplier choices, all 21 possible moves in the 5 selections, five score tables, keyboard, six widths')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
