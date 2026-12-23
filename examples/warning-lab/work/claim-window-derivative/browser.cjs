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
  const button=k=>p.locator('[data-k="'+k+'"]')
  const select=j=>p.locator('[data-j="'+j+'"]')
  const triple=async()=>Promise.all(['a','b','c','answer'].map(id=>text('#'+id).then(Number)))
  assert.deepEqual(await triple(),[52,67,97,0])
  await shot('46')
  await p.keyboard.press('Tab')
  await select(42).focus()
  await p.keyboard.press('ArrowRight')
  assert.equal(await text('#answer'),'3')
  await p.keyboard.press('Home')
  assert.equal(await text('#answer'),'4')
  await p.keyboard.press('End')
  assert.equal(await text('#answer'),'2')
  await button(14).click()
  assert.deepEqual(await triple(),[12,14,19,1])
  await button(16).click()
  assert.deepEqual(await triple(),[16,16,32,16])
  await p.locator('#depth').focus()
  await p.keyboard.press('End')
  assert.equal(await text('#depthValue'),'93')
  assert.equal(await text('#lb'),'97 bits')
  await p.click('#reset')
  assert.equal(await text('#lb'),'14 bits')
  const verified=await p.evaluate(()=>{
    let checked=0
    for(const k of [46,14,16]){
      document.querySelector('[data-k="'+k+'"]').click()
      const di=document.getElementById('depth'),r=data[k]
      for(let d=+di.min;d<=+di.max;d++){
        di.value=String(d)
        di.dispatchEvent(new Event('input'))
        for(let j=r.order;j<=r.height;j++){
          document.querySelector('[data-j="'+j+'"]').click()
          const w=r.depth+r.fee-j
          for(let [offset,i] of [[-1,'a'],[0,'b'],[1,'c']]){
            const expected=r.counts[w+offset],actual=+document.getElementById(i).textContent
            if(actual!==expected || document.getElementById('l'+i).textContent!==(d+r.fee-j+offset)+' bits')throw Error('count at '+[k,d,j,i])
          }
          if(+document.getElementById('answer').textContent!==r.values[j-r.order])throw Error('order at '+[k,d,j])
          checked++
        }
      }
    }
    return checked
  })
  assert.equal(verified,9*77+5*82+93)
  for(const w of [360,320,768,1280]){
    await p.setViewportSize({width:w,height:870})
    for(const k of [14,16,46]){
      await button(k).click()
      await p.locator('#depth').focus()
      await p.keyboard.press('End')
      for(const j of await p.locator('[data-j]').all()){
        await j.click()
        await fit()
      }
      await p.click('#reset')
      if(w===360&&k===46)await shot('phone')
    }
    for(const el of await p.locator('summary').all())await el.click()
    await fit()
  }
  assert.deepEqual(errors,[])
  console.log('PASS',verified,'settings matched scan counts, keyboard, reset, four widths and no network requests')
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
