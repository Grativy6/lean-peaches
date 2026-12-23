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
  const go=async i=>{await click('tab'+i);await p.locator('#p'+i).waitFor();await fit()}
  assert.equal(await p.title(),'One takes six · Claim Window')
  await shot('one')
  assert.equal(await text('#remain'),'18 of 18')
  for(let j=1;j<=6;j++){
    await click('nextQ')
    assert.equal(await text('#turn'),j+' of 6 used')
    if(j===5)assert.equal(await text('#remain'),'2 of 18')
  }
  assert.equal(await text('#remain'),'1 of 18')
  await click('backQ');assert.equal(await text('#remain'),'2 of 18')
  await click('trap'); assert.ok(await p.isVisible('#trapText'));assert.equal(await text('#question'),'Input 17. Reported label 1.')
  assert.ok(await p.evaluate(()=>R.every(r=>[0n,1n,123456789n].every(j=>identify(j*M+BigInt(r)).label===r))))
  for(let r of [...Array(17).keys(),32]){
    await click('num'+r);await click('finishQ')
    assert.equal(await text('#question'),'The label is '+r+'.')
    assert.equal(await text('#remain'),'1 of 18')
    assert.ok(!await p.isVisible('#trapText'))
  }
  await click('drop4')
  assert.match(await text('#collision'),/eleven/)
  for(let t of [2,3,4,5,7,8,9,11,13,16,32]){
    await click('drop'+t);assert.ok((await text('#collision')).includes('Without test '+t+','));await click('drop'+t)
  }
  await go(1)
  assert.equal(await text('#rank'),'Sufficient')
  await click('q739');assert.match(await text('#loss'),/three new/);await click('q821');await shot('two')
  assert.equal(await text('#rank'),'Incomplete')
  assert.equal(await p.locator('#slips button').count(),5)
  for(let j=0;j<5;j++){await click('ex'+j);assert.match(await text('#verify'),/739 and 821/)}
  await click('q739');assert.equal(await text('#rank'),'Sufficient')
  await click('restore');assert.match(await text('#qleft'),/171 of 171/)
  await p.selectOption('#single','149');assert.match(await text('#verify'),/Only 149 rejects/)
  assert.equal(await p.evaluate(()=>{
    let n=0;for(const o of Array.from(document.querySelector('#single').options).slice(1)){
      const s=document.querySelector('#single');s.value=o.value;s.dispatchEvent(new Event('change'))
      if(!document.getElementById('verify').textContent.includes('Only '+o.value+' rejects'))throw Error(o.value)
      n++
    }
    return n
  }),169)
  await go(2)
  for(let i=0;i<17;i++){
    await click('lift'+i);assert.match(await text('#proof'),/impossible/)
  }
  await p.selectOption('#label','32')
  await p.evaluate(()=>{const r=document.getElementById('copy');r.value=r.max;r.dispatchEvent(new Event('input'))})
  assert.equal(await text('#ival'),'96')
  assert.match(await text('#candidate'),/^[0-9]{41}$/)
  await shot('steps')
  await go(3)
  assert.match(await text('#cost'),/24 distinct/)
  await click('a32');assert.equal(await text('#price'),'1')
  assert.equal(await p.evaluate(()=>{
    const x=document.getElementById('multi');let n=0
    for(let i=17;i<=100;i++){
      x.value=i;x.dispatchEvent(new Event('input'))
      const price=BigInt(document.getElementById('price').textContent)
      if(price!==(i===32?1n:69720375229712477164533808935312303556800n/BigInt(i)))throw Error(i)
      if(document.querySelectorAll('#cores .zero').length===1)n++
    }
    return n
  }),60)
  await click('a17');await shot('cost')
  for(const width of [900,768,375,320]){
    await p.setViewportSize({width,height:842})
    for(let i=0;i<4;i++){
      await go(i)
      if(i===0){await click('num1');await click('finishQ');await click('drop8');await fit()}
      if(i===1){await click('restore');await click('q739');await click('q821');await fit()}
      if(width===375&&i<2)await shot('mobile'+i)
    }
  }
  await go(2);await p.reload()
  assert.ok(await p.isVisible('#p2'))
  await fit()
  console.log("PASS offline, 18 paths, 11 fixed omissions, 171 individual tests, five joint witnesses, 17 lifts, 54 large and small label reads, 84 multiplier settings, 5 widths and deep link")
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
