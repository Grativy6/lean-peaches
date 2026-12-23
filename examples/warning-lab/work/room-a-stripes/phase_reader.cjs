'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const archive=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const rows=JSON.parse(fs.readFileSync(path.join(archive,'word-control.json'),'utf8')).rows
async function go(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:985}})
  const errors=[]
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.on('pageerror',e=>errors.push(e.message))
  await page.goto(pathToFileURL(path.join(__dirname,'phase.html')).href)
  async function shot(name){
   if(!process.argv[2])return
   const dest=path.join(process.argv[2],name+'.png')
   assert(!fs.existsSync(dest))
   await page.screenshot({path:dest,fullPage:true})
  }
  await shot('complex-wide')
  const text=id=>page.locator('#'+id).textContent()
  for(const r of rows){
   await page.locator('#k').fill(String(r.k))
   assert.equal(+(await text('complex')),r.k)
   assert.equal(+(await text('binary')),r.distinct)
   assert.equal(await page.locator('.dot').count(),r.k)
   assert.equal(await page.locator('#choice button').count(),Math.ceil(r.k/2))
   assert((await text('words')).includes(r.raw.toLocaleString('en-US')))
   const good=await page.evaluate(k=>{
    for(let j=1;j<=Math.floor(k/2);j++){
     choose(j)
     const get=id=>document.getElementById(id).textContent
     if(Math.abs(+get('factors')+Number(get('integral').slice(2))-Number(get('correction').slice(2))-j)>.00002)return false
     if(get('total')!=='≈ '+j)return false
    }
    if(k%2){choose(0);if(!document.getElementById('bill').hidden)return false}
    return true
   },r.k)
   assert(good)
  }
  await page.locator('#presets button').nth(2).click()
  await page.locator('#choice button').nth(5).click()
  assert.equal(await text('title'),'Pair 6 of 7')
  await page.locator('#plot [data-pair="2"]').last().click()
  assert.equal(await text('title'),'Pair 2 of 7')
  for(const w of [1130,940,826,825,720,540,420,390,360,320]){
   await page.setViewportSize({width:w,height:895})
   await page.locator('#presets button').last().click()
   if(w===390)await shot('complex-phone')
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
   await page.locator('#presets button').first().click()
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  }
  assert.deepEqual(errors,[])
  console.log('PASS offline Chrome',browser.version(),'17 allowances, all 72 pairs, all 9 odd real roots, 10 widths')
 }finally{await browser.close()}
}
go().catch(e=>{console.error(e);process.exitCode=1})
