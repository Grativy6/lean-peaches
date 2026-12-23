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
  const text=sel=>p.locator(sel).textContent()
  const dir=process.argv[3]
  if(dir)await p.screenshot({path:path.join(dir,'initial.png')})
  assert.match(await text('#status'),/step 15\./)
  await p.click('#key button:nth-child(4)')
  await p.selectOption('#width','6')
  await p.selectOption('#reading','63')
  await p.click('#finder button:nth-child(16)')
  assert.equal(await p.locator('#key button').allTextContents().then(a=>a.join('')),'1111')
  const result=await p.evaluate(()=>{
    let vectors=0,traces=0,branches=0
    const total=Array(17).fill(1n),expected=[]
    for(let n=0;n<=1039;n++){
      if(n)for(let j=16;j>=1;j--)total[j]+=total[j-1]
      expected.push(total[16])
    }
    for(let b=1;b<=6;b++){
      $('#width').value=b;changeWidth()
      let N=1<<b
      const seen=new Set()
      for(let val=0;val<N;val++){
        $('#reading').value=val;refresh()
        const all=Array.from(document.querySelectorAll('#finder strong'),v=>Number(v.textContent))
        if(all.length!==16)throw Error('missing start')
        const future=new Set()
        for(const [r,n]of all.entries()){
          if(!(0<=n&&n<16*N&&n%16===r&&Number(expected[n]%BigInt(N))===val))throw Error('wrong representative')
          seen.add(n); vectors++
          const out=[]
          for(let j=0;j<16;j++)out.push(Number(expected[n+j]%BigInt(N)))
          future.add(out.join('/'))
          choose(r)
          const got=Array.from(document.querySelectorAll('#timeline .slot span:first-of-type'),x=>Number(x.textContent))
          if(got.join('/')!==out.join('/'))throw Error('trace')
          const top=Array.from(document.querySelectorAll('#timeline .slot .different'))
          if(!top.length)throw Error('merged')
          traces+=16
        }
        if(future.size!==16)throw Error('collision')
        branches++
      }
      if(seen.size!==16*N)throw Error('unvisited representative')
    }
    return {vectors,traces,branches}
  })
  console.log('PASS complete displayed state periods vs Pascal addition',result)
  await p.click('#reset')
  assert.match(await text('#status'),/step 15\./)
  await p.click('#go')
  assert.equal(await text('#step'),'2,881,672,198')
  await p.click('#go')
  assert.equal((await text('#step')).replaceAll(',',''),'3257871544172165753509584148569178267379177339884056001826297304286443884533046664226053924821521597542410556960396039206792876733388029966')
  assert(await p.isDisabled('#go'))
  for(const [k,n] of [[2,'26'],[4,'1033'],[8,'7941'],[16,'2881672198'],[32,'20472207342352065541']]){
    await p.selectOption('#limit',String(k));await p.click('#go')
    assert.equal((await text('#step')).replaceAll(',',''),n)
    if(k===2){
      await p.click('#go')
      assert.equal(await text('#step'),'90')
      assert.match(await text('#again'),/Hit!/)
      assert(await p.isDisabled('#go'))
    }
  }
  await p.click('#restart')
  assert.equal(await text('#step'),'66')
  await p.click('[href="#why"]')
  assert(await p.locator('#why p').first().isVisible())
  await p.click('#why summary')
  console.log('PASS all five jump settings including 6 to 26 to 90 and both displayed steps for sixteen')
  for(const width of [1120,900,830,540,390,320]){
    await p.setViewportSize({width,height:840})
    if(dir&&width===390){await p.locator('#observe').evaluate(el=>el.scrollIntoView());await p.screenshot({path:path.join(dir,'phone.png')})}
    await p.selectOption('#width','6');await p.selectOption('#reading','63')
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    await p.click('#reset')
  }
  assert.deepEqual(errors,[])
  console.log('PASS six widths, no network or page errors')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
