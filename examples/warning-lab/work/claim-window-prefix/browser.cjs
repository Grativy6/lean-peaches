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

  const click=id=>p.locator('#'+id).click()
  const pane=async i=>{await click('tab'+i);await p.locator('#p'+i).waitFor();await fit()}
  const move=async (id,v)=>p.evaluate(([id,v])=>{
   const el=document.getElementById(id);el.value=v;el.dispatchEvent(new Event('input'))
  },[id,v])
  assert.equal(await text('#pass'),'Sixteen agree')
  assert.equal((await text('#bits')).length,4201)
  assert.match(await text('#highLab'),/90 zeros/);assert.match(await text('#lowLab'),/84 zeros/)
  assert.equal(await text('#front'),'83')
  await shot('first')
  await click('plus')
  assert.equal(await text('#powRes'),'30')
  assert.equal(await text('#valRes'),'49')
  assert.match(await text('#compareText'),/All 83/)
  await click('at85');assert.match(await text('#result'),/85/)
  await shot('fail')
  await click('at75');assert.match(await text('#result'),/91/)
  await click('vary')
  assert.match(await text('#result'),/Both ends/)
  await click('reset')
  assert.equal(await text('#back'),'83')
  const counts=await p.evaluate(()=>{
    function trial(change){
      let choices=[]
      document.getElementById(change?'vary':'fixed').click()
      for(let i=0;i<=166;i++){
        const el=document.getElementById('bitsplit');el.value=i;el.dispatchEvent(new Event('input'))
        const b=document.getElementById('bits').textContent
        const x=BigInt('0b'+b),u=1n<<4200n
        if(document.querySelectorAll('#bits mark').length!==166||document.querySelectorAll('#bits b').length!==2)throw Error('reading markers')
        if(!(x>u && x<2n*u))throw Error('length')
        const passes=x%(1n<<BigInt(i))===0n&&x>>BigInt(4200-(166-i))===1n<<BigInt(166-i)
        if(passes===document.getElementById('result').classList.contains('fail'))throw Error(i)
        if(passes)choices.push(i)
        if(document.querySelectorAll('.primes .pass').length!==16)throw Error('prime count')
      }
      return choices
    }
    return [trial(false),trial(true)]
  })
  assert.deepEqual(counts[0],[76,77,78,79,80,81,82,83,84]);assert.equal(counts[1].length,167)
  await click('reset')
  for(const q of [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]){
    await click('prime'+q);assert.equal(await text('#match'),q===83?'Different':'Equal')
  }
  await pane(1)
  await shot('cutoff')
  for(const [f,c1,c2] of [[97,12611,1499],[101,12611,1499],[103,15451,1798],[107,17977,2054]]){
   await click('f'+f)
   assert.equal(await text('#nRemain'),'19')
   assert.equal(+(await text('#limit')).replaceAll(',',''),c1-1)
   assert.equal(+(await text('#nTests')).replaceAll(',',''),c2)
   await move('knob',0);await click('switch')
   assert.match(await text('#trail'),/no possible row/)
   assert.equal(await text('#nRemain'),'18')
   assert.equal(+(await text('#limit')).replaceAll(',',''),c1)
   await fit()
  }
  await click('f101');await click('given');assert.equal(await text('#limit'),'11,716')
  await click('switch');assert.equal(await text('#limit'),'11,717')
  await click('free');assert.equal(await text('#limit'),'12,610')
  await pane(2);await shot('rate')
  assert.equal(await text('#rateCount'),'240 exponents')
  await click('edge');assert.match(await text('#rateCount'),/progression/)
  await click('faster');assert.match(await text('#rateCount'),/240/)
  const tested=await p.evaluate(()=>{
    let N=0
    for(let k=2;k<=32;k++)for(let h=1;h<=36;h++){
      const kr=document.getElementById('allow'),hr=document.getElementById('rate')
      kr.value=k;hr.value=h;hr.dispatchEvent(new Event('input'))
      const box=document.getElementById('rateCount').textContent
      if(h>=k){if(!box.includes('progression'))throw Error(k+' '+h)}
      else{
        const q=(k%2===0?1:1+(k>>1)+Math.floor(Math.log2(k)))*k
        const groups=Math.floor((h-1)/(k-h))+1
        if(parseInt(box.replaceAll(',',''))!==q*groups)throw Error([k,h,box])
      }
      N++
    }
    return N
  })
  assert.equal(tested,1116)
  for(const width of [900,768,375,320]){
    await p.setViewportSize({width,height:842})
    for(let i=0;i<3;i++){
      await pane(i)
      if(i===0){await click('reset');await click('plus')}
      if(i===1){await click('f107');await click('switch')}
      if(i===2){await move('allow',31);await move('rate',30)}
      if(width===375)await shot('phone'+i)
      await fit()
    }
  }
  await pane(1);await p.reload()
  assert.ok(await p.isVisible('#p1'))
  console.log('PASS offline. All 167 splits in both modes, 17 primes, five cutoff scenarios, 1116 reading rates, 5 widths, hash route and no remote request.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
