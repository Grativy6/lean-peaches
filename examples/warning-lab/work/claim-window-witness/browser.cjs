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
  assert.equal(await text('#who'),'179,516-bit row')
  assert.equal(await text('#survivors'),'4 positions')
  await shot('pauses')
  await p.click('#longer')
  assert.equal(await text('#survivors'),'1 position')
  await p.click('[data-l="31"]')
  assert.equal(await text('#survivors'),'0 positions')
  await p.click('[data-i="1"]')
  assert.equal(await text('#payment'),'32')
  await p.click('#take')
  assert.equal(await text('#available'),'36')
  assert.equal(await text('#minimum'),'7,458')
  await p.click('#equals')
  await shot('straight')
  assert.equal(await text('#outcome'),'Equality · one bit short')
  await p.click('#up')
  assert.equal(await text('#outcome'),'Enough for the tail')
  assert.equal(await text('#available'),'424,321')
  await p.click('#down')
  await p.click('#bend')
  await shot('bend')
  await p.click('[data-t="6"]')
  assert.equal(await text('#minimum'),'5,688,607')
  await p.click('#pass')
  assert.equal(await text('#outcome'),'Enough for the tail')
  const summary=await p.evaluate(()=>{
    let price=0,rec=0
    for(let u=0;u<=1048576;u+=31){
      const m=estimate(u,0).min
      for(const a of [m-1,m]){
        const R=30n*BigInt(a),B=R-256n*BigInt(u+16)
        const exact=B>0n&&B*B>4n*(16n*BigInt(u+3)+R)*53248n
        if(estimate(u,a).paid!==exact||exact!==(a===m))throw Error('integer price '+u)
        price++
      }
    }
    showTab(1)
    for(let i=0;i<16;i++){
      choose(i)
      for(let t=0;t<data[i].sites.length;t++){
        site=t;display()
        if(+el('payment').textContent.replaceAll(',','')!==data[i].sites[t].u+data[i].top-3)throw Error('trailing')
        const z=data[i].sites[t]
        if(el('bits').textContent!==(z.above+'0'.repeat(data[i].top)+z.below).split('').reverse().join(''))throw Error('direction')
        if(el('bits').querySelector('b').textContent!=='1'||el('bits').querySelector('span').nextSibling.textContent[0]!=='1')throw Error('endpoints')
        rec++
      }
    }
    for(let i=1;i<=31;i++){
      threshold(i)
      if(document.querySelectorAll('.live').length!==data.filter(x=>x.counts[i-1]>0).length)throw Error('threshold')
    }
    return {price,rec}
  })
  console.log(summary)
  await p.click('[data-l="21"]')
  await p.click('[data-bar="7"]')
  await p.click('[data-copy="4"]')
  await p.click('[data-i="9"]')
  await p.setViewportSize({width:390,height:860})
  await shot('pocket')
  for(const w of [320,360,390,510,700,775,841,920,1000,1140]){
    await p.setViewportSize({width:w,height:900})
    await p.click('#tab2');await fit()
    await p.click('#tab1');await fit()
  }
  assert.deepEqual(errors,[])
  console.log("PASS measurements, all 31 thresholds, equality switch, verdict checks, 10 browser widths offline")
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exit(1)})
