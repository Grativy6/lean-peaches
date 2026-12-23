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

  const click=selector=>p.locator(selector).click()
  const pick=async(t)=>{await p.selectOption('#k',{value:String(t)});assert.equal(await p.inputValue('#k'),String(t));await fit()}
  assert.match(await text('#call'),/1,039/)
  assert.match(await text('#meterLabel'),/17 trailing zeros30 needed/)
  await shot('rival')
  await click('#slots button >> nth=0')
  assert.equal(await p.isVisible('#depth'),false)
  await click('[data-t="4"]')
  assert.equal(await p.locator('#slots button').count(),17)
  assert.equal(await p.locator('#slots button.pass').count(),0)
  await click('[data-t="5"]')
  assert.match(await text('#bars'),/39,332,467,330,881/)
  assert.match(await text('#bars'),/65,628,995,799/)
  await shot('split')
  for(let t=2;t<=20;t++){
    await pick(t)
    assert.equal(await text('#scope'),t>17?'Integer example':'Lean result')
    const count=await p.locator('#slots button').count()
    assert.equal(count,({2:27,3:11,4:17})[t]||0)
    if(count){
      for(let idx=0;idx<count;idx++){
        const el=p.locator('#slots button').nth(idx)
        await el.click()
        assert.equal(await p.isVisible('#depth'),(await el.getAttribute('class')).includes('pass'))
        await fit()
      }
    }else assert.equal(await text('#call'),'Too large to fit')
  }
  await click('[data-view="parity"]')
  await click('#toggle')
  assert.match(await text('#parityCall'),/Extra powers/)
  await shot('pair')
  await click('#three')
  assert.match(await text('#parityCall'),/matches/)
  const seq=await p.evaluate(()=>{
    let total=0
    for(let k of [3,7,15,31,63,127,255,511,1023]){
      const pk=document.querySelector('#pk'), a=document.querySelector('#x'), b=document.querySelector('#y')
      pk.value=k
      for(let x=1;x<=18;x++)for(let y=1;y<=18;y++){
        if(k>127&&x!==3&&x!==17)continue
        a.value=x;b.value=y
        pk.dispatchEvent(new Event('change'))
        const expected=x===y?'Same row twice':k===3||(x+y)%2===0?'The count matches':'Extra powers of two'
        if(document.querySelector('#parityCall').textContent!==expected)throw Error([k,x,y])
        total++
      }
    }
    return total
  })
  await fit()
  await click('[data-view="space"]')
  assert.equal(await text('#bitsCall'),'68 bits saved')
  await shot('scale')
  await click('[data-a="5"]')
  assert.equal(await text('#saved'),'4 bits suffice')
  await p.fill('#ak','12')
  assert.equal(await p.getAttribute('#ak','aria-invalid'),'true')
  for(let d=0;d<=14;d++){
    await p.locator('#scales button').nth(d).click()
    let bonus=0
    for(let i=1;i<=d;i++)bonus+=1+Math.floor(i/2)
    assert.equal(await text('#bitsCall'),(5+bonus)+' bits saved')
  }
  for(const width of [375,320,768,980]){
    await p.setViewportSize({width,height:829})
    await fit()
    await click('[data-view="parity"]')
    await fit()
    await click('[data-view="rivals"]')
    for(let t=2;t<=20;t++)await pick(t)
    await pick(3)
    if(width===375)await shot('mobile')
    await click('[data-view="space"]')
    await fit()
  }
  assert.deepEqual(errors,[])
  console.log('PASS 19 splits, 55 positions,',seq,'pairs, 15 scales, invalid entry, 5 widths, offline')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
