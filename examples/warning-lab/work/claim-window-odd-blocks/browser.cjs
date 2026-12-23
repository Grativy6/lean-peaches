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
  const opening=async()=>{
    assert.equal(await text('#saved'),'64×')
    assert.equal(await text('#factor'),'4×')
    assert.equal(await text('#rowTitle'),'63 runs')
    assert.match(await text('#mark'),/costs one bit/)
  }
  await opening()
  if(dir)await p.screenshot({path:path.join(dir,'final-wide.png'),fullPage:true})
  await p.click('#high');assert.equal(await text('#rowTitle'),'127 runs')
  assert.match(await text('#filter'),/twos/);assert.match(await text('#exact'),/predicts 15.*gives 15/)
  await p.click('#half');await opening()
  await p.click('#off');assert.equal(await text('#factor'),'1×')
  await p.click('#best');assert.match(await text('#exact'),/exactly/)
  await p.click('#seven');await p.click('#high');assert.match(await text('#exact'),/predicts 9.*gives 9/)
  await p.click('#large');assert.equal(await text('#saved'),'4,096×')
  await p.fill('#n','1000000');await p.locator('#n').blur()
  assert(await p.isDisabled('#later'))
  await p.fill('#n','0');await p.locator('#n').blur();assert.match(await text('#mark'),/No overflow is possible/)
  await p.locator('#k').press('ArrowLeft');assert.equal(await text('#out'),'253')
  const results=await p.evaluate(()=>{
   const totals=Array(256).fill(1n)
   let cases=0,formula=0,later=[]
   const stock=[]
   for(let k=3;k<256;k+=2){
    const x=bounds(k);stock[k]=x
    if((x.C<<BigInt(x.d))!==x.cap||x.previous!==x.cap<<BigInt(x.old-x.d)||8n*x.cap>3n*4n**BigInt(k))throw Error('cutoff')
    if((x.factor===4)!==(/^1+$/.test(k.toString(2))))throw Error('factor')
   }
   for(let n=0;n<=600;n++){
    for(let k=3;k<=255;k+=2){
      const x=stock[k],z=inspect(x,n)
      if(totals[k]!==z.s)throw Error('legal count')
      if(z.apply){formula++;if(z.v!==z.power)throw Error('valuation')}
      if(z.h){
        if(!z.valid||8n*z.N>3n*4n**BigInt(k))throw Error('lost a real hit')
        if(n!==2*k+1)later.push([n,k])
      }
      cases++
    }
    for(let k=255;k>0;k--)totals[k]+=totals[k-1]
   }
   return {cases,formula,later}
  })
  console.log(results)
  assert.deepEqual(results.later,[[23,3]])
  await p.click('#reset');await opening()
  await p.setViewportSize({width:390,height:844})
  if(dir)await p.screenshot({path:path.join(dir,'final-phone.png'),fullPage:true})
  for(const w of [320,360,390,600,755,940,1120]){
    await p.setViewportSize({width:w,height:850})
    await p.click('#large')
    await p.locator('.collapse summary').first().click()
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    assert(await p.evaluate(()=>Array.from(document.querySelectorAll('.band,.wide')).every(e=>e.scrollWidth<=e.clientWidth+1)))
    await p.locator('.collapse summary').first().click()
  }
  await p.click('a[href="#why"]')
  await p.click('#why summary');assert(await p.locator('#why p').first().isVisible())
  assert.deepEqual(errors,[])
  console.log('PASS controls, arithmetic, thresholds, seven sizes, no external requests')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
