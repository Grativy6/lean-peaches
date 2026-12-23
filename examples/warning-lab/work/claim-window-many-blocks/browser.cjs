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

  const click=s=>p.locator(s).click()
  assert.equal(await text('#expected'),'8')
  assert.equal(await text('#actual'),'10')
  await shot('failure')
  await click('[data-d="16"]')
  assert.match(await text('#fail'),/holds/)
  await click('[data-d="17"]')
  await click('[data-i="17"]')
  assert.match(await text('#fail'),/breaks/)
  await click('[data-i="3"]')
  assert.match(await text('#fail'),/holds/)
  const trials=await p.evaluate(()=>{
    let cases=0
    for(let b=1;b<=17;b++){
      blocks(b)
      for(const c of document.querySelectorAll('[data-i]')){
        c.click()
        for(let j=0;j<16;j++){
           const s=document.querySelector('#pairStep')
           s.value=j;s.dispatchEvent(new Event('input'))
           const mismatch=b===17&&['1','17'].includes(c.dataset.i)
           if(mismatch!==document.querySelector('#fail').textContent.includes('breaks'))throw Error([b,c.dataset.i,j])
           cases++
        }
      }
    }
    return cases
  })
  assert.equal(trials,1296)
  await click('[data-view="all"]')
  const result=await p.evaluate(()=>{
    let calls=0,inside=[]
    for(const el of document.querySelectorAll('[data-n]')){
      el.click();document.querySelector('#test').click();calls++
      if(document.querySelector('#who').textContent.includes('fits'))inside.push(document.querySelector('#ending').textContent)
      if(!document.querySelector('#test').disabled)throw Error('unchecked')
    }
    return [calls,inside]
  })
  assert.deepEqual(result,[137,['275']])
  await click('[data-n="0"]'); await click('#test')
  assert.match(await text('#calc'),/precisely/)
  await shot('success')
  await click('[data-view="odd"]')
  for(let k=1;k<=137;k+=2){
    await p.selectOption('#k',{value:String(k)})
    if(k>=5)assert.equal(await text('#answer'),'Only row '+(2*k+1))
    if(k===3)assert.equal(await text('#answer'),'7 and 23')
    if(k===1)assert.match(await text('#answer'),/15/)
    assert.equal((await text('#type')).includes('missing'),k===91||k===123)
  }
  await click('[data-k="91"]')
  await shot('missing')
  for(const width of [375,320,768,940]){
    await p.setViewportSize({width,height:820})
    for(const tab of ['odd','all','breaks']){
      await click('[data-view="'+tab+'"]')
      await fit()
      const exp=p.locator('#'+tab+' summary')
      await exp.click();await fit();await exp.click()
      if(tab==='breaks'&&width===375)await shot('phone')
    }
  }
  console.log('PASS 1,296 comparisons, 137 witness recomputations, all 69 odd allowances, 5 widths, offline')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
