'use strict'
// Local file tests against exact integer records. No connection to a live browser session.
const {chromium}=require('playwright')
const path=require('node:path')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')
const assert=require('node:assert/strict')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const file=path.join(__dirname,'inspect.html')
const data=JSON.parse(fs.readFileSync(path.join(dir,'exact-count.json'),'utf8')
  .replace(/(?<=[\[,])(\d+)(?=[,\]])/g,'"$1"'))
const K=1082027908414798n
const rows=data.rows.map(r=>r.map(BigInt))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:945}})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(file).href)
  const text=id=>page.locator('#'+id).textContent()
  assert.equal(await text('answer'),'Exactly one root')
  assert.equal(await page.locator('#map .tile').count(),148)
  assert.equal(await page.locator('#map .loss').count(),8)
  assert.equal(await page.locator('#map .gain').count(),3)
  const payload=await page.evaluate(()=>records)
  const lines=rows.map(([a,d,c,v,code,H,x,early,tot,count])=>[a,d,c,code===0n?-1n:x,H,tot,count].join(','))
  assert.deepEqual(payload.split('\n'),lines)
  const probes=[]
  for(const [i,[a,d,c,v,code,H,x]] of rows.entries()){
   const span=1n<<H, base=1n<<d
   const words=new Set([a,a+base,a+span-base,a+base*((K-a)/base),a+base*((c+base-a)/base)])
   if(code!==0n){words.add(x);if(x>=base)words.add(x-base);words.add(x+base)}
   for(let y of words){
    y%=span
    if(y<0n||y%base!==a)continue
    const want=(y>c&&y<=K)||(code!==0n&&y===x)
    for(const t of [0n,1n,123456789123456789n]){
     probes.push([String(y+t*span),i,String(y),want,String(H)])
    }
   }
  }
  const bad=await page.evaluate(cases=>cases.filter(([n,i,y,w,h])=>{
    const z=classify(BigInt(n))
    return z.index!==i||String(z.y)!==y||z.ok!==w||String(z.r.H)!==h
  }),probes)
  assert.deepEqual(bad,[])
  const fit=async()=>assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  const select=async value=>{await page.fill('#number',value);await page.locator('#entry button').click()}
  const screenshot=async name=>{
   if(process.argv[2]){
    const dest=path.join(process.argv[2],name+'.png')
    assert(!fs.existsSync(dest))
    await page.screenshot({path:dest,fullPage:true})
   }
  }
  await screenshot('wide')
  await page.click('[data-n="99"]')
  assert.equal(await text('answer'),'No root')
  assert.match(await text('width'),/55 bits/)
  await page.click('[data-n="1681428156776480"]')
  assert.equal(await text('answer'),'Exactly one root')
  assert.match(await text('result'),/reserved/)
  await select('19,052,474,878,617,608')
  assert.equal(await text('answer'),'Exactly one root')
  assert.match(await text('result'),/reserved/)
  await select('19,052,474,878,617,609')
  assert.equal(await text('answer'),'Exactly one root')
  assert.match(await text('result'),/1,038,076,369,135,625/)
  await select('72,057,594,037,928,034')
  assert.equal(await text('answer'),'Exactly one root')
  await select('72,057,594,037,928,035')
  assert.equal(await text('answer'),'No root')
  for(const value of ['-1','1.7','', '3e5','1,22']){
    await select(value)
    assert((await text('error')).length>0)
  }
  for(const w of [1152,875,841,840,650,540,412,390,360,320]){
   await page.setViewportSize({width:w,height:835})
   await page.click('[data-n="99"]')
   await fit()
   if(w===390)await screenshot('narrow')
   await select('1'.repeat(100))
   await fit()
   await page.click('[data-n="1082027908414799"]')
   assert.equal(await text('answer'),'No root')
   await fit()
  }
  const ok=await page.evaluate(()=>{
   for(let i=0;i<table.length;i++){
    select(i)
    if(current!==i||document.querySelectorAll('#map .current').length!==1)return false
   }
   return true
  })
  assert(ok)
  await page.click('#next')
  assert.match(await text('region'),/^Region 1 /)
  await page.click('#prev')
  assert.match(await text('region'),/^Region 148 /)
  await page.click('summary')
  await page.click('[data-n="0"]')
  assert.equal(await text('answer'),'No root')
  assert.match(await text('width'),/50 bits/)
  await page.click('[data-n="562949953421312"]')
  assert.equal(await text('answer'),'Exactly one root')
  assert.match(await text('width'),/50 bits/)
  await fit()
  assert.deepEqual(errors,[])
  console.log('PASS offline Chrome',browser.version(),probes.length,'exact integer inputs, 148 tiles, 10 widths, 5 invalid entries, 49 vs 50 bits')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
