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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'paired-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()

  assert.equal(await text('#total'),'44')
  assert.equal(await text('#gone'),'1');assert.equal(await text('#new'),'1')
  assert.match(await text('#example'),/37 and 293 → 109/)
  assert.match(await text('#example'),/10 → 118/)
  await shot('count')
  await p.click('[data-p=clean]')
  assert.equal(await text('#gone'),'0');assert.equal(await text('#new'),'0')
  await p.click('[data-p=long]')
  assert.equal(await text('#total'),'46')
  const source=require('./cells.json')
  for(const model of source){
    await p.click('[data-k="'+model.k+'"]')
    await fit()
    assert.equal(await p.locator('button.cell.false').count(),model.fake.length)
    let completed=await p.evaluate((x)=>{
      let n=0
      for(let i=0;i<20;i++){
        for(let j=0;j<16;j++){
          const D=i+1,L=j+1,b=document.querySelector('button[data-d="'+D+'"][data-l="'+L+'"]')
          b.click()
          const exact=x.k===14?D>=12&&L>=5&&L<=D-1:D>=11&&L>=9&&L<=Math.max(D-3,9)
          const num=s=>Number(document.getElementById(s).textContent.replaceAll(',',''))
          if(num('root')!==x.k-2||num('total')!==x.totals[i][j]||num('new')!==x.totals[i][j]-x.roots[j]||
            num('gone')!==x.k-2-x.roots[j]||b.classList.contains('good')!==exact)throw Error([x.k,D,L])
          if(b.classList.contains('false')!==x.fake.some(a=>a.d===D&&a.L===L))throw Error('false total')
          n++
        }
      }
      return n
    },model)
    assert.equal(completed,320)
    await p.click('#next')
    assert.equal(await p.locator('#detail').getAttribute('class'),'detail false')
    await p.click('[data-tab="1"]')
    await p.click('#almost')
    assert.equal(await p.locator('#first').textContent(),await p.locator('#second').textContent())
    await p.click('#jump')
    assert.notEqual(await text('#first'),await text('#second'))
    assert.equal(await p.locator('#first span.off').count(),model.match-model.L0)
    assert.equal(await p.locator('#first span.hot').count(),1)
    if(model.k===46)await shot('skip')
    await p.click('[data-tab="0"]')
  }
  for(const width of [320,390,768,1000]){
    await p.setViewportSize({width,height:850})
    for(const k of [14,46]){
      await p.click('[data-k="'+k+'"]')
      await fit();await p.click('#next');await fit()
      if(width===390&&k===46)await shot('phone')
      await p.click('[data-tab="1"]');await p.click('#jump')
      await fit()
      await p.click('[data-tab="0"]')
    }
  }
  console.log('PASS 640 cells, 12 deceptive totals, both bit controls, five viewport widths and no external requests')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
