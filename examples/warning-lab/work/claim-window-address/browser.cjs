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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'address-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()

  const data=require('./addresses.json')
  assert.equal(await text('#guarantee'),'0')
  assert.deepEqual(await p.locator('#traces .word strong').allTextContents(),['61','61'])
  await shot('six')
  await p.click('#toggle')
  assert.equal(await text('#guarantee'),'39')
  assert.deepEqual(await p.locator('#traces .word strong').allTextContents(),['61','125'])
  await shot('seven')
  let cases=0
  const order=x=>{let p=0;while(x%2n===0n){x/=2n;p++}return p}
  for(let z of data){
    await p.click('[data-k="'+z.k+'"]')
    for(let [i,r] of z.depths.entries()){
      await p.selectOption('#depth',String(i))
      for(let l=0;l<=z.L;l++){
        await p.locator('#dial').evaluate((e,n)=>{e.value=n;e.dispatchEvent(new Event("input"))},l)
        let d=r.d+4
        const keep=new Map()
        for(let [w,n] of r.res){
          const v=w%(2**l)
          if(keep.has(v))d=Math.min(d,order(BigInt(n)-keep.get(v)))
          else keep.set(v,BigInt(n))
        }
        assert.equal(await text('#guarantee'),String(d))
        assert.equal(await p.locator('.word .hide').count(),2*(z.L-l))
        assert.equal(await p.locator('#table b').count(),z.k)
        assert.equal(await p.locator('#machine button[aria-pressed=true] b').textContent(),String(d))
        assert.equal(await text('#verdict'),l===z.L?'Different readings.':'The readings still agree.')
        if(d)assert.equal((await text('#places')).replaceAll(' ',''), (BigInt(r.res.find(e=>e[0]===r.hot[0])[1])%(1n<<BigInt(d))).toString(2).padStart(d,'0'))
        cases++
      }
      await fit()
    }
  }
  for (const w of [320,390,768]){
    await p.setViewportSize({width:w,height:844})
    for(const k of [16,18,20]){
      await p.click('[data-k="'+k+'"]');await p.selectOption('#depth','2');await p.click('#toggle')
      await fit()
      const spill=await p.evaluate(()=>[...document.querySelectorAll('body *')].filter(e=>e.getBoundingClientRect().right>innerWidth+2).map(x=>[x.id,x.tagName]))
      assert.deepEqual(spill,[])
    }
    if(w===390)await shot('phone')
  }
  await p.click('#reset')
  await p.locator('#machine button').nth(7).click()
  assert.equal(await text('#guarantee'),'39')
  console.log('PASS',cases,'interfaces recomputed from full period tables. Four viewport widths, reset, next, chart controls and the 61/125 pair.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
