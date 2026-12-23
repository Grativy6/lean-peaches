'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true,viewport:{width:1180,height:960},acceptDownloads:true})
  const errors=[]
  p.on('pageerror',e=>errors.push(String(e)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const label=async()=>p.locator('#outcome').innerText()
  const click=s=>p.locator(s).click()
  const check=async text=>assert.equal((await label()).toLowerCase(),text)
  const open=async raw=>p.locator('#upload').setInputFiles({name:'history.json',mimeType:'application/json',buffer:raw})
  const msg=async t=>p.getByText(t,{exact:false}).waitFor({timeout:4000})
  const shot=async name=>{if(process.argv[2])await p.screenshot({path:path.join(process.argv[2],name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await check('blocked')
  for(const [x,v] of [[10,'clear'],[12,'blocked'],[15,'mixed']]){
    await click('[data-pair="'+x+'"]');await check(v)
  }
  await shot('free-151-mixed')
  const controls=await p.evaluate(()=>{
    const counts={clear:0,mixed:0,blocked:0}
    for(let i=0;i<8;i++){
      document.querySelector('#pairs [data-pair="'+i+'"]').click()
      for(const mask of [1,2,3]){
        document.querySelector('[data-s="'+mask+'"]').click()
        const a=[i,15-i].filter((x,j)=>(mask&(1<<j))!==0)
        const blocked=a.filter(x=>(x&12)===12||(x&3)===3).length
        const answer=blocked===0?'clear':blocked===a.length?'blocked':'mixed'
        if(answer!==document.getElementById('outcome').innerText.toLowerCase())throw Error([i,mask])
        if(mask===3)counts[answer]++
      }
    }
    return counts
  })
  assert.deepEqual(controls,{clear:2,mixed:5,blocked:1})
  await click('[data-pair="15"]')
  await p.locator('[data-id="0"]').press('Enter')
  assert.equal(await p.getAttribute('[data-id="4"]','aria-pressed'),'true')
  await p.locator('[data-id="0"]').press('Space')
  assert.equal(await p.getAttribute('[data-id="4"]','aria-pressed'),'false')
  for(const name of ['self','clear','blocked','mixed']){
    const raw=fs.readFileSync(path.join(__dirname,'receipts',name+'.json'))
    await open(raw)
    await msg('Recomputed both histories')
    await check(name==='self'?'blocked':name)
    const download=p.waitForEvent('download')
    await click('#save')
    const file=await download
    const saved=fs.readFileSync(await file.path())
    assert.deepEqual(JSON.parse(saved),JSON.parse(raw))
    await click('#self')
    await open(saved);await msg('Recomputed both histories')
    await check(name==='self'?'blocked':name)
  }
  const sample=JSON.parse(fs.readFileSync(path.join(__dirname,'receipts','mixed.json')))
  for(const change of [{admitted:0},{historyII:'0101'},{decision:'clear'},{checks:[]},{rule:'other'}]){
    await click('[data-pair="10"]')
    await open(Buffer.from(JSON.stringify({...sample,...change})))
    await msg('could not be verified')
    await check('clear')
  }
  for(const width of [1180,768,390,320]){
    await p.setViewportSize({width,height:886})
    await click('[data-pair="15"]');await fit()
    for(const [n,t] of [[1,'blocked'],[2,'clear'],[3,'mixed']]){
      await click('[data-s="'+n+'"]');await check(t);await fit()
    }
    await click('#self');await check('blocked');await fit()
    if(width===390)await shot('free-151-phone')
  }
  assert.deepEqual(errors,[])
  console.log('PASS offline, 24 pair and scope combinations, self-loop, keyboard, four receipt round trips, five rejected changes and four widths')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
