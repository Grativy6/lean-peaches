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
  assert.equal(await text('#options'),'2')
  assert.equal(await text('#actual'),'1,285,624')
  assert.equal(await text('#rival'),'989,614')
  assert.match(await text('#bitsMax'),/^1 bit for/)
  await shot('first')
  await p.click('#forth')
  assert.equal(await text('#options'),'2')
  await p.click('#forth')
  assert.equal(await text('#options'),'1')
  assert.equal(await text('#rival'),'1,285,624')
  assert.match(await text('#reason'),/29.*2, while.*20/)
  await p.click('#friends')
  assert.equal(await text('#options'),'16')
  assert.equal(await text('#worst'),'17')
  assert.match(await text('#bitsNow'),/^4 private bits/)
  assert.match(await text('#bitsMax'),/^5 bits/)
  await p.click('#prev')
  await p.click('#next')
  await shot('friends')
  await p.click('#solve')
  assert.equal(await text('#options'),'1')
  const checks=await p.evaluate(()=>{
    const raw=(f,msg)=>{if(!f)throw Error(msg)}
    let plotted=0,rows=0,stamps=0
    for(const group of census){
      let i=0
      for(let n=3*group.k+1;n<=group.threshold;n++){
        const obj=record(group.k,n)
        rows++
        if(obj.steps[0].labels===1n)continue
        const v=group.wide[i++]
        if(!v)throw Error('unrecorded row')
        raw([n,Number(obj.steps[0].labels),Number(obj.steps[0].options),Number(obj.H)].join(',')===v.join(','),'plot')
        plotted++
      }
      raw(i===group.wide.length,'missing row')
    }
    for(const [k,n] of presets){
      const o=record(k,n)
      for(const z of o.steps){
        for(const i of [0n,z.options-1n]){
          const x=z.start+i*z.D
          raw(o.low<=x&&x<=o.high,'bound')
          for(let j=-z.a;j<=k;j++){
            const r=j<0?anchor(k,-j):1n<<BigInt(j)
            raw(mod(o.L*(x-r),o.n-BigInt(j))===0n,'stamp')
            stamps++
          }
        }
      }
    }
    raw(mod(420n*989614n,29n)===20n&&mod(420n*1285624n,29n)===2n,'negative')
    return [rows,plotted,stamps]
  })
  assert.equal(checks[1],619)
  console.log('PASS all graph rows, ambiguous points and individual remainder checks',checks)
  await p.click('#clockTab')
  await p.click('#twenty')
  assert.match(await text('#expLabel'),/0 of 3/)
  assert.match(await text('#explainExp'),/row 26/)
  await p.click('#huge')
  assert.match(await text('#expLabel'),/3 of 3/)
  assert.match(await text('#explainExp'),/6,704,088,313,500,305,334,978,617/)
  await shot('large')
  await p.click('#real90');assert.match(await text('#confirm'),/90.*4,096/)
  await p.click('#real23');assert.match(await text('#confirm'),/23.*2,048/)
  await p.click('#earlier');await p.click('#later')
  const positions=await p.evaluate(()=>{
    const m=[]
    for(let e=0;e<660;e++){
      if(agree(e)===3)m.push(e)
      const n=locate(7,e,Math.max(e+1,4)),v=1n<<BigInt(e)
      if(!(choose(n+1n,7)<=v&&v<choose(n+2n,7)))throw Error('bracket '+e)
    }
    return m
  })
  assert.deepEqual(positions,[565])
  console.log('PASS 660 clock positions, only 565 agrees')
  await p.click('#plotTab')
  assert.equal(await text('#allRows'),'137')
  assert.equal(await text('#lastRow'),'3,136')
  await p.click('#special')
  assert.equal(await text('#allRows'),'482')
  assert.equal(await text('#actualRows'),'481')
  assert.match(await text('#picked'),/^Row 83 /)
  await shot('special')
  await p.click('#inspect')
  assert.equal(await text('#options'),'1')
  assert.equal(await text('#worst'),'2')
  await p.click('#plotTab')
  await p.click('#last')
  assert.match(await text('#picked'),/14,161/)
  await p.click('#lower');await p.click('#higher')
  await p.click('#inspect')
  assert.equal(await text('#options'),'2')
  await p.click('#solve')
  assert.equal(await text('#options'),'1')
  await p.click('#recordTab')
  for(const width of [320,375,680,768,980]){
    await p.setViewportSize({width,height:870})
    for(const k of [0,1,5,6,9]){
      await p.selectOption('#caseSelect',String(k))
      await fit()
      if(width===375&&k===0)await shot('phone')
      await p.click('#solve');await fit()
    }
    await p.click('#clockTab');await p.click('#huge');await fit()
    await p.click('#plotTab');await p.click('#s16');await fit()
    await p.click('#recordTab')
  }
  assert.deepEqual(errors,[])
  console.log('PASS three views and six widths, no outside requests')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
