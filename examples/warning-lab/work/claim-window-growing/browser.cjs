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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'checked-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  assert.equal(await text('#right'),'92')
  assert.equal(await text('#left'),'33')
  assert.equal(await text('#result'),'No false match')
  const initial=await text('#rowNumber')
  await shot('opening')
  await p.locator('#slider').focus()
  await p.keyboard.press('ArrowRight')
  assert.equal(await text('#rowNumber'),initial)
  assert.equal(await text('#result'),'A false match exists')
  await p.click('#plus')
  assert.equal(await text('#right'),'94')
  assert.equal(await text('#result'),'No false match')
  await p.click('#fail')
  assert.equal(await text('#right'),'95')
  await p.click('#fail')
  assert.equal(await text('#right'),'92')
  await p.click('#normal')
  assert.equal(await text('#tally'),'0 ruled out · 125 possible')
  await p.click('#extra')
  const batch=await p.evaluate(()=>{
    let total=0,bad=0
    const expected=[[3,4,10,11,34,48,109,114,129],[0,11,15,79,82],[92,94,95]]
    for(let i=0;i<3;i++){
      document.querySelector('[data-i="'+i+'"]').click()
      for(let added of [1,0]){
        document.getElementById(added?'extra':'normal').click()
        const slider=document.getElementById('slider'),W=[130,128,124][i]+added
        if(+slider.max!==W)throw Error('budget '+i)
        for(let j=0;j<=W;j++){
          slider.value=j;slider.dispatchEvent(new Event('input'))
          const blocked=!!added&&expected[i].includes(j)
          if((document.getElementById('result').textContent==='No false match')!==blocked)throw Error('verdict '+[i,W,j])
          if(+document.getElementById('left').textContent!==W-j||+document.getElementById('right').textContent!==j)throw Error('split')
          let r=BigInt(document.getElementById('rowNumber').textContent),p=1n,s=1n
          for(let t=1n;t<=24n;t++){p=p*(r+1n-t)/t;s+=p}
          const b=BigInt(i===0?4199:4200),between=s-(1n<<b)
          if(between<=0n||s>=(2n<<b)||between%(1n<<BigInt(j))!==0n)throw Error('integer row')
          if((s>>(b-BigInt(W-j))===1n<<BigInt(W-j))===blocked)throw Error('top check')
          for(let m of [131071n,524287n,8191n,...(i===2?[29n]:[])])if(between%m!==0n)throw Error('remainder')
          if(document.querySelectorAll('#remainders tr').length!==(i===2?4:3))throw Error('visible checks')
          total++
          bad+=+blocked
        }
      }
    }
    return [total,bad]
  })
  assert.deepEqual(batch,[773,17])
  await p.click('[data-j="93"]')
  assert.equal(await text('#right'),'93')
  await p.click('[data-j="92"]')
  await p.click('[data-d="91"]')
  assert.equal(await text('#result'),'A false match exists')
  await p.click('#reset')
  for(const w of [320,360,560,840,1220]){
    await p.setViewportSize({width:w,height:925})
    for(const i of [0,1,2]){
      await p.locator('[data-i="'+i+'"]').click()
      await p.evaluate(()=>document.querySelectorAll('details').forEach(e=>e.open=true))
      await fit()
      await p.evaluate(()=>document.querySelectorAll('details').forEach(e=>e.open=false))
    }
    if(w===360)await shot('phone')
    if(w===1220){await p.click('#plus');await shot('neighbor')}
  }
  assert.deepEqual(errors,[])
  console.log('PASS 773 splits including all 17 ruled out, independent browser counts, same-row change at 92/93, keyboard, five widths and no network.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
