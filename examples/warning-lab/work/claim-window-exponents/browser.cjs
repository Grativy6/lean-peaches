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

  const click=id=>p.click('#'+id),val=id=>text('#'+id)
  const open=async i=>{await click('tab'+i);await p.waitForSelector(['#home','#lifts','#gap','#reader'][i]);await fit()}
  assert.equal(await val('state'),'Excluded')
  await shot('home')
  await p.evaluate(()=>{
    const get=k=>document.getElementById(k)
    for(let [j,b] of [...get('choices').children].entries()){
      b.click()
      const expected=j<17?'No warning':j===32?'Known hit':'Excluded'
      if(get('state').textContent!==expected)throw Error('initial '+j)
    }
    for(let i=0;i<=33;i++){
      const a=get('cut');a.value=i;a.dispatchEvent(new Event('input'))
      if(!get('howMany').textContent.startsWith(i+' /'))throw Error('anchor')
    }
  })
  await p.click('[data-b="M32"]')
  assert.equal(await val('rem'),'32');assert.match(await val('state'),/Passes/)
  await p.fill('#b','-1');assert.equal(await val('state'),'Waiting')
  await p.fill('#b','9025222055850127024443928182003554119123456789234456')
  assert.equal(await val('rem'),(9025222055850127024443928182003554119123456789234456n%144403552893600n).toLocaleString('en-US'))
  await p.click('[data-b="17"]')
  await open(1);await shot('lifts')
  await p.locator('#map button[aria-pressed=true]').press('ArrowLeft')
  assert.equal(await val('candidate'),'7')
  const cases=await p.evaluate(()=>{
    const get=k=>document.getElementById(k),nums=[2,3,5,17,19,23,29,31]
    let total=0,live=0,period=720720
    for(const [i,v] of [...get('primeSteps').children].entries()){
       v.click()
       const all=[...get('map').querySelectorAll('button')]
       if(all.length!==18*nums[i])throw Error('grid')
       for(const b of all){
          const r=Number(b.dataset.row),c=Number(b.dataset.col),n=r+c*period,q=Number(b.dataset.miss)
          if((c===0)!==(q===0))throw Error('prime label')
          b.click()
          const actual=Number(get('candidate').textContent.replaceAll(',',''))
          const hits=Number(get('hist').querySelector('.hot span').textContent)
          if(actual!==n||((hits>0)!==(c===0)))throw Error('direct period '+n)
          total++;if(c===0)live++
       }
       period*=nums[i]
    }
    return [total,live,period]
  })
  assert.deepEqual(cases,[2322,144,144403552893600])
  await click('first')
  await click('next')
  await open(2);await shot('gap')
  for(let a=17;a<=31;a++){
    await p.click('[data-a="'+a+'"]')
    assert.equal(await val('cofactor'),(144403552893600/a).toLocaleString('en-US'))
    assert.ok(await p.locator('#primes>div:not(.dim)').count()>=10)
  }
  await click('try17');await p.waitForSelector('#home')
  assert.equal(await val('state'),'Excluded')
  await open(3);await shot('reader')
  await p.evaluate(()=>{
    const get=id=>document.getElementById(id)
    for(let [i,b] of [...get('dial').children].entries()){
      b.click()
      let term=1n,sum=1n
      for(let k=1n;k<=16n;k++){term=term*(BigInt(i)+1n-k)/k;sum+=term}
      const tags=Array.from({length:17},(_,j)=>j).concat(32)
      const r=tags.find(x=>2n**BigInt(x)%37n===sum%37n)
      if(get('label').textContent!==String(r??'No match'))throw Error('read '+i)
    }
    for(let d=1;d<=37;d++){
       const price=get('dialCost');price.value=d;price.dispatchEvent(new Event('input'))
       if((get('powTags').textContent==='18 / 18')!==(d===37))throw Error('power price')
       if((get('expTags').textContent==='18 / 18')!==(d>=33))throw Error('exponent price')
    }
  })
  await p.locator('#dial button').nth(17).click();await p.click('[data-d="33"]')
  for(const w of [910,810,390,320]){
    await p.setViewportSize({width:w,height:875})
    for(let i=0;i<4;i++){
      await open(i)
      if(w===390)await shot('phone'+i)
    }
  }
  await p.reload();await p.waitForSelector('#reader');await fit()
  console.log('PASS 34 initial states, all 2322 cells with 144 survivors, 15 divisors, 37 row labels and moduli, keyboard, exact large input, 5 widths, offline reload')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
