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
  const fs=require('node:fs')
  const survey=JSON.parse(fs.readFileSync(path.resolve(__dirname,'survey.json'),'utf8'))
  const expected=JSON.parse(fs.readFileSync(path.resolve(__dirname,'keys.json'),'utf8'))
  assert.equal(await text('#candidates'),'474')
  assert.equal(await text('#maybes'),'21')
  assert.equal(await text('#left'),'0')
  assert.match(await text('#reason'),/clock 19 requires position 0 and clock 37 requires 1/)
  await shot('desk')
  await p.click('#pin')
  await p.click('[data-row="47"]');await p.click('#pin');await p.click('#other')
  assert.equal(await text('#left'),'2')
  assert.match(await text('#which'),/142.*61/)
  assert.equal(await text('#status'),'Still open')
  await shot('alternate')
  await p.click('#pin')
  assert.match(await text('#msg'),/misses a pinned row/)
  await p.click('#original')
  assert.match(await text('#msg'),/Lean checked/)
  assert.ok(await p.isDisabled('#other'))
  await p.click('#reset')
  await p.click('#back');await p.click('#forth');await p.click('#hint')
  await p.click('#survey summary');await p.click('#keyNext');await p.click('#applyKey')
  assert.equal(await p.locator('#saved button').count(),3)
  await p.click('#keyPrev');await p.click('#applyKey')
  await p.click('#survey summary')
  const panels=await p.evaluate(()=>{
    let pairs=0,groups=0
    const out=[]
    for(let i=0;i<rows.length;i++)for(let j=i;j<rows.length;j++){
      const pin=[rows[i],rows[j]],v=alternative(pin)
      if(!v||!pin.every(a=>fail(a,v))||equivalent(v,original))throw Error('pair')
      pairs++
      if(j>i)for(let t=j+1;t<rows.length;t++){
        const chosen=pin.concat(rows[t]),alt=alternative(chosen);groups++
        if(!alt)out.push(chosen)
        else if(equivalent(alt,original)||!chosen.every(a=>fail(a,alt)))throw Error('alternate')
      }
    }
    return [pairs,groups,out,keys,menu17.length]
  })
  assert.deepEqual(panels,[231,1330,expected.keys,expected.keys,187])
  console.log('PASS 231 row pairs, 1330 triples and 28 identifying keys')
  const verdict=await p.evaluate(s=>s.tests.filter(n=>!fail(n,s.full)),survey.clocks)
  assert.deepEqual(verdict,[])
  await p.click('#branchTab')
  assert.equal(await text('#used'),'3')
  assert.equal(await text('#varying'),'2')
  await shot('trap')
  const trees=await p.evaluate(()=>Array.from(sizes.keys()).map(k=>{
     const q=work(k,true)
     return {k,levels:q.levels,candidates:q.candidates,picked:q.picked}
  }))
  for(const c of survey.cases){
    const {k,levels,candidates,picked}=c
    assert.deepEqual(trees.find(q=>q.k===k),{k,levels,candidates,picked})
  }
  console.log('PASS 451 factor witnesses, 15 trees, 4734 degree and delay triples, every request list')
  await p.click('#full17');assert.equal(await text('#varying'),'17')
  await p.click('#lost46');assert.equal(await text('#cost'),'2')
  assert.equal(await text('#available'),'46')
  await shot('missing')
  await p.click('#after');assert.equal(await text('#available'),'44')
  await p.click('#before');await p.selectOption('#cell',{label:'Branch 10 · degree 2'})
  await p.locator('#depth').press('End')
  assert.equal(await text('#now'),'Level 9 / 9')
  await p.click('#blindTab')
  await p.click('#openInputs')
  assert.match(await text('#truth'),/Row 35 .*One bit needed.*Row 36 .*No extra bit/)
  await p.click('#openInputs')
  const copy=await text('#twins')
  await p.click('#swap');assert.equal(await text('#twins'),copy)
  await p.click('#compareDials');await shot('dials')
  await p.click('#compareBit');await p.click('#openInputs')
  assert.match(await text('#truth'),/Row 36 .*No extra bit.*Row 35 .*One bit needed/)
  await shot('bit')
  for(let k=3;k<=23;k+=2){
    await p.selectOption('#blindk',String(k));await p.click('#compareRows')
    assert.equal(await p.locator('#twins .token strong').allTextContents().then(x=>x.join('')),'000000')
    await p.click('#compareDials')
    assert.ok(!(await text('#twins')).includes('NaN'))
    await p.click('#compareBit')
    assert.match(await text('#twins'),/Last bit = 0.*Last bit = 1/)
  }
  for(const width of [320,375,680,768,980]){
    await p.setViewportSize({width,height:820})
    await p.click('#clocksTab');await fit()
    if(width===375)await shot('phone')
    await p.click('#blindTab');await fit()
    await p.click('#branchTab');await p.click('#lost46');await fit()
    await p.selectOption('#swaps','23')
    await p.locator('#depth').press('End')
    await p.locator('#cells button').last().click();await fit()
  }
  assert.deepEqual(errors,[])
  console.log('PASS 11 adjacent-row examples, 3 views, 6 screen widths, no network or page errors')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
