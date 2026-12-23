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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  assert.equal(await text('#roots'),'44')
  await shot('grid')
  const check=await p.evaluate(()=>{
    let deficits=0,discCount=0,ring=0,reject=0
    for(let i=2;i<=2048;i++){
      select(i)
      if(census[i-2][0]!==i||census[i-2][3]!==0||+E('roots').textContent.replaceAll(',','')!==census[i-2][1])throw Error('counts')
      if(E('gap').textContent==='2')deficits++
      if(i<=256){
        if((E('gap').textContent==='2')!==E('disc').textContent.includes('Nonsquare'))throw Error('disc')
        discCount++
      }
    }
    for(const a of data){
      if(type(a)==='marked'){ring++;continue}
      if(type(a)==='quiet')continue
      const r=remCount(a[5]);if(r!==0&&(r&(r-1))===0)throw Error('row check')
      reject++
    }
    select(46)
    return {deficits,discCount,ring,reject}
  })
  console.log(check)
  assert.deepEqual(check,{deficits:127,discCount:255,ring:6,reject:586})
  await p.click('#mistake')
  assert.equal(await text('#allow'),'59')
  await p.click('[data-k="590"]')
  assert.match(await text('#why'),/disagrees/)
  await p.click('[data-k="206"]')
  assert.match(await text('#disc'),/odd\. Even/)
  await p.click('#overlay')
  await p.locator('#grid').press('ArrowLeft')
  assert.equal(await text('#allow'),'205')
  await p.click('#tab2')
  assert.equal(await text('#which'),'Row 93')
  await p.click('#after')
  assert.match(await text('#proof'),/excluded/)
  await shot('positions')
  await p.click('#last')
  assert.equal(await text('#sn'),'16')
  const n=await p.evaluate(()=>{
    for(let i=0;i<data.length;i++){
      show(Math.floor(i/17),i%17)
      if(+E('tested').textContent.replaceAll(',','')!==remCount(data[i][5]))throw Error('display')
      if(E('proof').textContent.includes('excluded')!==(type(data[i])==='out'))throw Error('result')
    }
    return data.length
  })
  assert.equal(n,748)
  await p.click('#row93')
  await p.locator('#lifts').press('ArrowRight')
  assert.equal(await text('#sn'),'6')
  await p.setViewportSize({width:390,height:850})
  await p.click('#tab1')
  await p.click('[data-k="46"]')
  await shot('phone')
  for(const w of [320,360,390,510,700,775,840,920,1000,1140]){
    await p.setViewportSize({width:w,height:900})
    await p.click('#tab2');await fit()
    await p.click('#tab1');await fit()
  }
  assert.deepEqual(errors,[])
  console.log("PASS 2047 census cells, 255 discriminants, all 748 lifts, controls and ten browser widths offline")
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exit(1)})
