'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const dir=process.argv[2],p=await browser.newPage({offline:true,viewport:{width:1140,height:955}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  const tap=async sel=>p.locator(sel).click({timeout:4000})
  assert.equal(await p.locator('.entry').count(),83)
  assert.equal(await p.locator('.entry a[href$=".html"]').count(),81)
  await tap('#toggle');assert.deepEqual(await p.locator('#line .diff').allTextContents(),['0','1'])
  await shot('lab');await tap('#toggle')
  await tap('[data-g="3"]');assert.equal(await p.locator('.entry:visible').count(),30)
  await tap('[data-g="-1"]')
  await p.fill('#find','seven meters');assert.equal(await p.locator('.entry:visible').count(),1)
  for(const query of ['three paths to no','137 swaps','first 83 bits','seventeenth test','two readings of 968','missing pair moves']){
    await p.fill('#find',query)
    assert.ok(await p.locator('.entry:visible').count(),query)
  }
  await p.fill('#find','no such title');assert.equal(await p.locator('.entry:visible').count(),0)
  await p.fill('#find','')
  for(const width of [320,390,820,1140]){
    await p.setViewportSize({width,height:890});await fit()
    if(width===390&&dir)await p.screenshot({path:path.join(dir,'mobile.png')})
  }
  const urls=await p.locator('.entry a[href$=".html"]').evaluateAll(es=>es.map(e=>e.href))
  assert.equal(new Set(urls).size,81)
  for(const url of urls){
    await p.goto(url)
    assert.ok(await p.title(),url)
    assert.ok((await p.locator('body').innerText()).length>75,url)
  }
  await p.goto(pathToFileURL(path.join(__dirname,'..','index.html')).href)
  if(dir)await p.screenshot({path:path.join(dir,'entry.png')})
  await tap('a[href="warning-lab/index.html"]')
  assert.match(await p.title(),/warning bit lab/)
  console.log('PASS gallery, mobile widths, 83 entries, 81 distinct offline experiments')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
