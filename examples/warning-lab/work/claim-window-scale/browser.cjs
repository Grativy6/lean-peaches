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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'clean-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  assert.equal(await text('#credit'),'27 trailing zeros')
  assert.equal(await text('#wid'),'3,355,438')
  await shot('desk')
  await p.click('[data-k="18"]')
  assert.equal(await text('#cost'),'× 128')
  assert.equal(await text('#match'),'33,554,375 ones')
  assert.equal(await text('#gap'),'67,108,752')
  await p.locator('#power').evaluate(x=>{x.value=6;x.dispatchEvent(new Event('input'))})
  assert.equal(await p.locator('#answer').getAttribute('data-ok'),'no')
  await p.click('[data-k="38"]')
  assert.match(await text('#match'),/zeros$/)
  const measures=require('./measurements.json')
  let c=0
  for(const r of measures){
    const result=await p.evaluate((k)=>{
      select(k)
      const row=data[k/2-1]
      return [row,$('wid').textContent,$('gap').textContent,$('answer').dataset.ok]
    },r.k)
    const {samples,guess,uniform,...expected}=r
    assert.equal(uniform,true)
    assert.deepEqual(expected,result[0])
    const length=33554432-r.price+r.credit
    assert.equal(Number(result[1].replaceAll(',','')),Math.floor(length/r.m))
    assert.equal(Number(result[2].replaceAll(',','')),2*(length+1))
    assert.equal(result[3],"yes")
    for(const [s,t] of samples){
      let x=BigInt(s)
      assert.equal(x%BigInt(r.G),0n)
      assert.equal((x>>BigInt(r.credit))&1n,1n)
      assert.equal(t,r.credit);c++
    }
    await fit()
  }
  await p.setViewportSize({width:390,height:846})
  for(const size of [320,390,744]){
    await p.setViewportSize({width:size,height:846})
    for(const v of measures){
      await p.selectOption('#allowance',String(v.k))
      const spill=await p.evaluate(()=>[...document.querySelectorAll('body *')].filter(x=>x.getBoundingClientRect().right>innerWidth+1).map(x=>[x.id,x.tagName]).slice(0,6))
      assert.deepEqual(spill,[],size+' view at '+v.k)
      await fit()
    }
  }
  await p.setViewportSize({width:390,height:846})
  await p.click('#reset');await fit();await shot('phone')
  console.log('PASS all 32 choices, '+c+' sample divisibilities and next digits, 18 and 20 controls, sign at 38, offline desktop and phone')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
