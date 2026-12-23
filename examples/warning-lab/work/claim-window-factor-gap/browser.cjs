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

  const compare=async()=>assert.equal(await text('#bit33'),await text('#bitOther'))
  assert.equal(await text('#rowN'),'2,097,185')
  assert.equal(await p.locator('#board button').count(),323)
  assert.equal(await p.locator('#board .fail').count(),160)
  await shot('clocks')
  await p.locator('#board button').nth(0).click()
  assert.equal(await text('#rowN'),'33')
  await p.keyboard.press('ArrowRight')
  assert.equal(await text('#rowN'),'2,097,185')
  await p.click('#firstFit')
  assert.equal(await text('#resultTitle'),'The clocks agree.')
  await p.click('#w42')
  assert.equal(await text('#rowN'),'351,843,720,888,353')
  await p.locator('#step').fill('71')
  await compare()
  for(const w of [1,17,42,64]){
    await p.locator('#width').fill(String(w))
    const tally=await p.evaluate(()=>{
      let rejected=0,accepted=0
      for(const el of document.querySelectorAll('#board button')){
        el.click()
        const row=BigInt(document.getElementById('rowN').textContent.replace(/,/g,''))
        if(document.getElementById('bit33').textContent!==document.getElementById('bitOther').textContent)throw Error('trace')
        let a=1n,b=1n
        for(let i=1n;i<=16n;i++){a=a*(row-i+1n)/i;b+=a}
        let pair=false
        for(let j=0n;j<72n;j++)if(((1n<<j)-b)%323n===0n){pair=true;break}
        if(pair===el.classList.contains('fail'))throw Error('pair')
        if(pair)accepted++;else rejected++
      }
      return [rejected,accepted]
    })
    assert.deepEqual(tally,[160,163])
  }
  await p.click('#tabGap')
  assert.equal(await text('#bigNum'),String(1n<<474n))
  assert.match(await text('#disconnected'),/second exclusion/)
  assert.equal(await p.locator('#inset').isVisible(),true)
  await shot('gap')
  await p.locator('#selectScale button').getByText('279',{exact:true}).click()
  assert.equal(await text('#bigNum'),String(1n<<550n))
  assert.equal(await p.locator('#inset').isVisible(),false)
  await shot('joined')
  await p.check('#odd')
  assert.equal(await text('#bigNum'),String(((1n<<279n)+1n)**2n/256n))
  await p.evaluate(()=>{
    for(const odd of [true,false]){
      document.getElementById('odd').checked=odd
      for(let i=0;i<=320;i++){
        const input=document.getElementById('power')
        input.value=i;input.dispatchEvent(new Event('input'))
        const k=(1n<<BigInt(i))+BigInt(+odd),a=3n*k+3n,r=k*k/(1n<<46n),l=k*k/256n
        let ceiling=r>a?r:a
        if(k>=1n<<279n||ceiling+1n>=(1n<<511n))ceiling=ceiling>l?ceiling:l
        if(document.getElementById('bigNum').textContent!==String(ceiling))throw Error('boundary '+i)
      }
    }
  })
  for(const width of [960,810,768,390,320]){
    await p.setViewportSize({width,height:855})
    for(const val of [0,4,48,137,260,279,320]){
      await p.locator('#power').fill(String(val));await fit()
    }
    await p.click('#tabClock')
    await p.click('#w17')
    await p.locator('#step').fill('0')
    if(width===390)await shot('phone')
    for(const val of [1,17,42,64]){
      await p.locator('#width').fill(String(val));await fit();await compare()
      await p.locator('#board button').last().click();await compare();await fit()
    }
    await p.click('#tabGap')
  }
  console.log('PASS 1,292 starts vs 72 direct powers, 642 scale settings, keyboard, six widths')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
