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

  assert.equal(await text('#count'),'968')
  assert.match(await text('#path'),/^1,096/)
  assert.equal(await text('#dying'),'192')
  assert.equal(await text('#answer'),'01  ·  Yes')
  await shot('nine')
  await p.click('#jump')
  assert.equal(await text('#count'),'968')
  assert.equal(await text('#dying'),'0')
  assert.match(await text('#path'),/^1,224/)
  assert.equal(await text('#right'),'712')
  assert.equal(await text('#answer'),'11  ·  No')
  await shot('eleven')
  await p.click('#next')
  assert.equal(await text('#count'),'1,224')
  await p.click('#back')
  assert.equal(await text('#count'),'968')
  for(const [i,n,c,e] of [[0,14,'124','64'],[1,29,'1,332','1,024']]){
    await p.locator('#choices button').nth(i).click()
    assert.equal(await text('#count'),c)
    assert.equal(await text('#dying'),e)
    if(n===14)await shot('fall')
    await p.click('#next')
    assert.equal(await text('#dying'),'0')
    await p.click('#back')
    await p.click('#jump')
    assert.equal(await text('#count'),c)
  }
  const tests=await p.evaluate(()=>{
    const seq=window.eval('all'),ans=[]
    for(const [index,s] of seq.entries()){
      document.querySelectorAll('#choices button')[index].click()
      const bars=document.querySelectorAll('#chart button')
      for(const [j,btn] of Array.from(bars).entries()){
        btn.click()
        const fmt=x=>x.toLocaleString('en-US')
        const here=idx=>idx>=Math.max(s.L,s.G)?s.C:s.series[idx].reduce((x,y)=>x+y)
        const expected=[1,2,3].map(i=>fmt(here(j+i))).join(' → ')
        if(document.getElementById('path').textContent!==expected||
           document.getElementById('count').textContent!==fmt(here(j))||
           document.getElementById('right').textContent!==fmt(2*here(j)-here(j+1)))throw Error([s.k,j])
      }
      ans.push(bars.length)
    }
    return ans
  })
  assert.deepEqual(tests,[15,23,15,20,20,20])
  for (const width of [800,375,320]){
    await p.setViewportSize({width,height:870})
    for (let i=0;i<6;i++){
      await p.locator('#choices button').nth(i).click()
      await fit()
      if(width===375&&i===1)await shot('phone')
    }
  }
  await p.locator('summary').first().click()
  await fit()
  console.log('PASS 113 columns, each next split and three forecasts, 968 pair, two drops, 320/375/800/1140')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
