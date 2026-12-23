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

  const file=require('node:fs')
  const read=async()=>{
    const promise=p.waitForEvent('download')
    await p.click('#save')
    const dl=await promise
    const chunks=[]
    for await (const chunk of await dl.createReadStream()) chunks.push(chunk)
    const value=Buffer.concat(chunks)
    await dl.delete()
    return value
  }
  assert.equal(await text('#bits'),'11,265')
  assert.equal(await text('#size'),'1,409 bytes')
  assert.equal(await text('#decimal'),String(1n<<11264n))
  assert.deepEqual(await read(),file.readFileSync('k17.bin'))
  await shot('size')
  await p.click('#prev')
  const low=await read()
  assert.equal(low.length,1408)
  assert.ok(low.every(v=>v===255))
  assert.equal(await text('#decimal'),String((1n<<11264n)-1n))
  assert.equal(await text('#bits'),'11,264')
  await p.click('#at')
  for(const n of [1,2,3,4,16,17,42,63,64,137,255,256,1024,99999,1000000]){
    await p.fill('#mult',String(n))
    const s=Math.floor(Math.log2(n)/2)+1
    assert.equal(await text('#level'),String(s))
    assert.equal(await text('#decimal'),String(1n<<BigInt(1024*(s+8))))
  }
  await p.locator('#examples button').nth(2).click()
  await p.click('#seePool')
  await shot('pool')
  for(const [i,total] of [[0,1],[1,5],[2,5],[3,0]]){
    await p.locator('#snap button').nth(i).click()
    assert.equal(await text('#actual'),total+' found')
    assert.equal(await p.locator('.track[data-hit=true]').count(),total)
  }
  await p.click('#tabGrid')
  await p.locator('#plot button').first().click()
  await p.keyboard.press('ArrowRight')
  assert.equal(await text('#t'),'t = 1')
  await shot('grid')
  const result=await p.evaluate(()=>{
    for(let q=2;q<=137;q++){
      const input=document.getElementById('q')
      input.value=q;input.dispatchEvent(new Event('input'))
      if(document.querySelectorAll('#plot button').length!==q)throw Error('wrong grid')
      if(Math.abs(+document.getElementById('net').textContent)>9)throw Error('deviation')
    }
    return true
  })
  assert.equal(result,true)
  for(const width of [960,805,768,390,320]){
    await p.setViewportSize({width,height:890})
    await p.click('#tabSize');await fit()
    if(width===390)await shot('mobile')
    await p.click('#prev');await fit();await p.click('#at')
    await p.click('#tabPool');await fit()
    await p.click('#tabGrid');await fit()
    await p.locator('#blocks button').nth(1).click()
    await fit()
    if(width===390)await shot('mobile-grid')
  }
  console.log('PASS exact 17 input and predecessor bytes, 15 multipliers, four endpoints, 136 blocks, keyboard, six widths')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
