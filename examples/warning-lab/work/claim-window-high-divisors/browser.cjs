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
  const enter=async(k)=>{
     await p.fill('#k',String(k))
     await p.press('#k','Enter')
     await fit()
  }
  assert.equal(await text('#title'),'Step 10 of 10')
  assert.equal(await text('#small'),'1,210,369')
  assert.equal(await text('#cap'),'765,765')
  await click('#before')
  assert.equal(await text('#small'),'161,793')
  assert.equal(await text('#state'),'Fits the size limit')
  await shot('last')
  await click('#next')
  await click('#verify')
  assert.match(await text('#testText'),/bit 0 fails and bit 1 passes/)
  await shot('exit')
  await click('#zero')
  await click('#verify')
  assert.equal(await text('#small'),'1')
  await click('#ribbon button >> nth=0')
  assert.equal(await text('#title'),'Step 1 of 10')
  await click('#prev')
  assert.ok(await p.isDisabled('#prev'))
  await click('[data-k="11"]')
  assert.match(await text('#outcomes'),/Two false leads/)
  await click('[data-l="1"]')
  assert.match(await text('#outcomes'),/Only halfway/)
  assert.equal(await p.locator('#elevenRows tr').count(),3)
  await shot('eleven')
  await enter(23)
  assert.equal(await text('#title'),'Step 23 of 23')
  await p.selectOption('#pair',{value:'0'})
  assert.match(await text('#wait'),/6 extra bits/)
  await click('[data-q="11"]')
  assert.match(await text('#wait'),/1 extra bit/)
  await click('#link')
  assert.equal(await p.inputValue('#k'),'11')
  await enter(18)
  assert.ok(await p.isVisible('#invalid'))
  assert.equal(await p.isVisible('#experiment'),false)
  await click('[data-k="1023"]')
  assert.equal(await text('#title'),'Step 983 of 983')
  await click('#verify')
  assert.ok(await p.isDisabled('#verify'))
  await shot('large')
  const full=await p.evaluate(()=>{
    let cases=0,probes=0,quarters=0
    for(let k=9;k<=1023;k+=2){
      if(k===11) continue
      pick(k)
      if(row.k!==k||low(row.finish-1)>row.cap||low(row.finish)<=row.cap)throw Error('first exit '+k)
      verify()
      cases++
      for(let j of (k<=63?Array.from({length:row.finish},(_,i)=>i):[0,Math.floor(row.finish/2),row.finish-1])){
        show(j);verify();probes++
      }
    }
    for(let k of [11,23,47])for(let i=0;i<15;i++){
      document.querySelector('#pair').selectedIndex=i;quarter(k);quarters++
    }
    return [cases,probes,quarters]
  })
  assert.equal(full[0],507)
  for(let width of [375,320,768,946]){
    await p.setViewportSize({width,height:844})
    for(let k of [11,17,23,63,95,1023]){
      await enter(k)
      if(k!==11){
        await click('#before')
        await fit()
        await click('#next')
        await click('#verify')
      }
      await click('#exact summary')
      await fit()
      await click('#exact summary')
      await fit()
      if(k===17&&width===375)await shot('mobile')
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS',full[0],'first exits,',full[1],'earlier states,',full[2],'quarter pairs, 11 exception, invalid input, 5 widths, offline')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
