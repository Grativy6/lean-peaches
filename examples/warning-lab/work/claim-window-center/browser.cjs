'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')

;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true,viewport:{width:1120,height:935}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const dir=process.argv[3]
  if(dir)await p.screenshot({path:path.join(dir,'desktop.png')})
  const checks=await p.evaluate(()=>{
    const row=[1n], hits=[]
    const costs=x=>x<=1n?0:(x-1n).toString(2).length
    for(let n=1;n<=100;n++){
      row.push(0n)
      for(let j=n;j>=1;j--)row[j]+=row[j-1]
      let sum=1n
      for(let k=1;k<=30;k++){
        sum+=row[k]||0n
        const x=price(k,n)
        const a=costs(sum),b=costs(sum+(n>k?1n:0n))
        if(x.legal!==sum||a!==x.lo||b!==x.hi)throw Error('count')
        if(n<=3*k+3&&(n===2*k+1)!==x.hit)throw Error('wrong band')
        if(x.hit&&n>2*k+1)hits.push(k+'-'+n)
      }
    }
    return {later:hits.sort(),dots:Array.from(document.querySelectorAll('[data-at]'),e=>e.getAttribute('data-at')).sort()}
  })
  assert.deepEqual(checks.later,checks.dots)
  assert.deepEqual(checks.dots,['1-15','1-31','1-63','1-7','2-90','3-23'])
  await p.click('#first');assert.equal(await text('#price'),'32 bits → 33 bits')
  await p.click('#end');assert.equal(await p.inputValue('#n'),'51')
  await p.click('#outside');assert.match(await text('#detail'),/Outside/)
  await p.click('#sharp');assert.equal(await text('#price'),'3 bits → 4 bits')
  await p.click('#rare');assert.equal(await text('#price'),'12 bits → 13 bits')
  await p.locator('[data-at="3-23"]').click()
  assert.equal(await p.inputValue('#n'),'23')
  assert.equal(await p.inputValue('#k'),'3')
  assert.equal(await text('#exact'),'2,048')
  await p.locator('#n').press('ArrowRight')
  assert.equal(await p.inputValue('#n'),'24')
  await p.click('a[href="#why"]')
  assert(await p.locator('#why p').first().isVisible())
  for(const width of [1120,890,780,505,390,320]){
    await p.setViewportSize({width,height:900})
    await p.evaluate(()=>set(30,100))
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    if(dir&&width===390){
      await p.locator('#map').evaluate(el=>el.scrollIntoView())
      await p.screenshot({path:path.join(dir,'phone.png')})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 3000 price comparisons, six later hits, direct point selection, keyboard, six sizes, offline')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
