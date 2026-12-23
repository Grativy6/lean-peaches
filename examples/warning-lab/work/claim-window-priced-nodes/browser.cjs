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

  const click=s=>p.locator(s).click()
  assert.equal(await text('#custom'),'351 bits')
  assert.equal(await text('#flat'),'1,781 bits')
  assert.equal(await text('#address'),'Row 98 needs 13 bits')
  assert.equal(await p.locator('#board button').count(),137)
  await shot('prices')
  await click('#remove')
  assert.match(await text('#audit'),/136 addresses/)
  assert.ok((await text('#alternate')).startsWith('1'))
  await shot('drop')
  await click('#restore')
  await click('[data-i="2146"]')
  assert.equal(await text('#bin'),'100001100010')
  await click('[data-tab="split"]')
  assert.match(await text('#number'),/2,560/)
  await click('#threshold')
  assert.match(await text('#number'),/2,816/)
  assert.match(await text('#reader'),/12 private/)
  await shot('fork')
  await click('[data-tab="returns"]')
  assert.match(await text('#trial'),/^Passes/)
  await click('[data-gap="42"]')
  assert.match(await text('#trial'),/^Fails/)
  await click('[data-gap="41"]')
  assert.match(await text('#inspect'),/binary digits/)
  await shot('return')
  await click('[data-tab="budget"]')
  const activity=await p.evaluate(()=>{
   let count=0,paid=0,depths=0
   for(const tab of document.querySelectorAll('[data-k]')){
     tab.click()
     for(const w of document.querySelectorAll('[data-i]')){
       w.click();count++
       const b=document.querySelector('#remove')
       if(!b.disabled){
         b.click();paid++
         if(document.querySelector('#challenge').hidden)throw Error('counter check')
         document.querySelector('#restore').click()
       }else if(+w.textContent!==0)throw Error('zero label')
     }
     const p=document.querySelector('#precision')
     for(let j=0;j<=+p.max;j++){p.value=j;p.dispatchEvent(new Event('input'));depths++}
   }
   const gap=document.querySelector('#gap')
   for(let i=6;i<=50;i++){gap.value=i;gap.dispatchEvent(new Event('input'))}
   return [count,paid,depths]
  })
  assert.equal(activity[0],275);assert.equal(activity[1],190)
  for(let width of [375,320,768,950]){
    await p.setViewportSize({width,height:850})
    for(const id of ['returns','budget','split']){
      await click('[data-tab="'+id+'"]')
      await fit()
      if(id!=='returns'){
        for(const k of [3,16,17,18,20,22,42,137]){
          await p.selectOption('#k',{value:String(k)})
          await fit()
        }
      }
      const summary=p.locator('#'+id+' summary')
      await summary.click();await fit();await summary.click()
      if(id==='budget'){
        await click('#remove');await fit()
        if(width===375)await shot('phone')
        await click('#restore')
      }
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS',activity[0],'addresses,',activity[1],'positive prices,',activity[2],'precisions, 45 gaps, 5 widths, offline')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
