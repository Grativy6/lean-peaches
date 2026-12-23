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
 const click=id=>p.locator(id).click({timeout:3000})
 assert.equal(await text('#period'),'42,336')
 assert.equal(await text('#common'),'42')
 await click('#half');assert.match(await text('#status'),/first difference/)
 await click('#set');await click('#plus');assert.match(await text('#status'),/Every later/)
 await click('#edge');assert.equal(await p.locator('#strip .diff').count(),0)
 await p.locator('#n').focus();await p.keyboard.press('ArrowRight')
 assert.match(await text('#status'),/Reading 17/)
 await p.locator('#strip button').last().click();await shot('boundary')
 await click('#odd');assert.equal(await text('#common'),'4')
 await click('#prime');assert.equal(await text('#period'),'67')
 const tested=await p.evaluate(()=>{
  let c=0
  for(let k=1;k<=64;k++)for(const m of [1n,2n,4n,6n,17n,42n,67n,137n,999n]){
   for(const d of [0n,1n,24n,42336n]){calc(k,m,137n,d);c++}
  }
  preset(64,999,1234567890123456789n,1)
  $('set').click()
  return c
 })
 assert.equal(tested,2304)
 for(const width of [320,390,820,1152]){
   await p.setViewportSize({width,height:924})
   await fit()
 }
 await click('#full');await shot('full')
 console.log('PASS exact period, half shift, seventeenth reading, odd exception, 2304 direct checks and four widths')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
