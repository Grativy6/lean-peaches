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
  const view=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await view()
  assert.equal(await text('#n'),'17')
  assert.equal(await text('#note'),'0')
  await shot('board')
  await p.click('#finish')
  assert.equal(await text('#verdict'),'Ring at +12')
  await p.click('#repeat')
  assert.equal(await text('#n'),'33')
  assert.equal(await text('#note'),'1')
  await p.click('#finish')
  assert.equal(await text('#verdict'),'Silent forever')
  await p.click('#flagMode')
  assert.equal(await text('#depth'),'0 / 8')
  await p.click('#repeat')
  await p.click('#finish')
  assert.equal(await text('#verdict'),'Ring at +12')
  await p.click('[data-mode=adapt]')
  assert.equal(await text('#note'),'?')
  await p.click('#advance')
  await p.click('#prev')
  await p.click('#finish')
  assert.equal(await text('#note'),'1')
  await p.click('[data-mode=fixed]')
  await p.click('#edit')
  assert.match(await text('#phase'),/All 15/)
  await p.click('[data-t="0"]')
  assert.match(await text('#phase'),/Three futures/)
  await shot('failure')
  await p.click('[data-t="0"]')
  await p.click('[data-row="29"]')
  await p.click('#finish')
  assert.equal(await text('#verdict'),'Ring now')
  await p.click('[data-mode=start]')
  await p.click('#pick')
  await p.click('#finish')
  assert.equal(await text('#depth'),'14 / 14')
  const data=await p.evaluate(()=>{
    let registers=0,progress=0,tests=0
    const widths={}
    for(const m of ['start','fixed','adapt','first','flag']){
      let max=0
      const paths=new Map()
      for(const v of all){
        const p=inspect(m,v,16)
        registers++
        if(p.schedules.length!==1||p.schedules[0]!==signal(v))throw Error('incorrect verdict')
        max=Math.max(max,p.list.length)
        const pre=m==='first'||m==='flag'?p.f:'private'
        for(let j=0;j<=p.end;j++){
          const q=inspect(m,v,j)
          if(!q.candidates.includes(v)||q.shown.length!==j)throw Error('lost actual start')
          if(j<p.end&&pre==='private'&&q.mark!==null)throw Error('early access')
          const key=JSON.stringify([pre,q.shown,q.observed])
          if(paths.has(key)&&paths.get(key)!==q.next)throw Error('query leaks unobserved data')
          paths.set(key,q.next)
          progress++
        }
      }
      widths[m]=max
    }
    const counts=Array(17).fill(0)
    for(let i=0;i<65536;i++){
      const a=seq(16).filter(t=>i&(1<<t))
      if(!collision(a))counts[a.length]++
      tests++
    }
    return {widths,registers,progress,tests,counts}
  })
  assert.deepEqual(data.widths,{start:14,fixed:10,adapt:8,first:5,flag:8})
  assert.deepEqual(data.counts.slice(10),[106,560,705,376,106,16,1])
  assert.ok(data.counts.slice(0,10).every(x=>!x))
  console.log(JSON.stringify(data))
  await p.click('#reset')
  await p.setViewportSize({width:390,height:850})
  await p.click('#advance')
  await shot('phone')
  await p.locator('summary').last().click()
  for(const w of [320,360,390,510,536,695,804,862,962,1000,1140]){
    await p.setViewportSize({width:w,height:910})
    await view()
    await p.click('[data-mode=fixed]')
    await p.click('#finish')
    await view()
  }
  assert.deepEqual(errors,[])
  console.log('PASS all starting phases, witnesses, masked decisions, sampling subsets, controls, offline desktop and mobile')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exit(1)})
