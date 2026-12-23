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

  const value=k=>text('#'+k)
  assert.equal(await value('chosen'),'84,966')
  assert.equal(await p.locator('button.lit').count(),17)
  assert.equal(await value('bill'),'5 bits')
  await p.locator('button.here').press('ArrowDown')
  assert.equal(await value('chosen'),'84,967')
  assert.equal(await value('word'),'01000')
  await p.locator('button.here').press('ArrowUp')
  await p.click('#unknown')
  assert.equal(await value('bill'),'9 bits')
  assert.equal(await value('word'),'010010000')
  assert.equal(await p.locator('button.lit').count(),289)
  await p.click('#known')
  await shot('field')
  await p.click('#peak')
  assert.match(await value('sum'),/1\.1801/)
  await p.evaluate(()=>{
   for(const shared of [false,true]){
    document.querySelector(shared?'#known':'#unknown').click()
    for (const [n,button] of [...document.querySelectorAll('#field button')].entries()){
      button.click()
      const i=Math.floor(n/17),j=n%17,r=i+17*j,x=84822+r
      if(+(document.querySelector('#chosen').textContent.replace(',',''))!==x)throw Error('position')
      if(document.querySelector('#word').textContent!==(shared?j:r).toString(2).padStart(shared?5:9,'0'))throw Error('bits')
      let sum=0
      for(let t=0;t<17;t++)sum+=2*(2972620476%(x+t))/(x+t)-1
      if(!document.querySelector('#sum').textContent.includes(sum.toFixed(4)))throw Error('error sum')
    }
   }
  })
  await p.click('#switch')
  await p.waitForSelector('#bound')
  assert.equal(await value('prev'),'1,409 bytes')
  assert.equal(await value('curr'),'116 bytes')
  assert.match(await value('edge'),/^10 00/)
  await fit()
  await shot('bound')
  await p.click('#before')
  assert.match(await value('edge'),/^0F FF/)
  assert.match(await value('size'),/924 bits .*116 bytes/)
  await p.click('[data-t="63"]')
  assert.equal(await value('curr'),'116 bytes')
  await p.click('[data-t="64"]')
  assert.equal(await value('curr'),'127 bytes')
  await p.click('#exact')
  await p.evaluate(()=>{
   for(let t=1;t<=256;t++){
    const b=document.querySelector('#times')
    b.value=t;b.dispatchEvent(new Event('input'))
    const s=Math.floor(Math.log2(t)/2)+1
    for(const base of [true,false]){
     document.getElementById(base?'exact':'before').click()
     const bits=84*(s+8)+Number(base)
     const label=document.querySelector('#size').textContent.replaceAll(',','')
     if(!label.includes(bits+' bits')||!label.includes(Math.ceil(bits/8)+' bytes'))throw Error('step '+t)
    }
   }
  })
  await p.click('[data-t="17"]')
  for (const width of [390,320,768,1024]){
    await p.setViewportSize({width,height:823})
    await fit()
    await p.click('#desk');await p.waitForSelector('#block')
    await p.locator('#field button').first().click()
    assert.equal(await value('chosen'),'84,822')
    await p.click('#unknown');await fit()
    if(width===390)await shot('phone')
    await p.click('#switch');await p.waitForSelector('#bound');await fit()
  }
  await p.reload()
  await p.waitForSelector('#bound')
  await fit()
  console.log('PASS 289 starts x 2 records, all sums, 256 multipliers on both sides, controls, keyboard, deep link, five widths, offline')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
