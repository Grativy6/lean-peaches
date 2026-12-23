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
  const slide=async (id,n)=>p.evaluate(([id,n])=>{
    const el=document.getElementById(id);el.value=n;el.dispatchEvent(new Event('input'))
  },[id,n])
  await click('classCheck')
  assert.match(await text('#testClasses'),/7,242 distinct remainders. 0 of the three/)
  await shot('start')
  for(let j=0;j<5;j++){
    assert.equal(await text('#count'),String([3,2,1,1,0][j]))
    assert.equal(await text('#cost'),['2 bits','1 bit','0 bits','0 bits','—'][j])
    assert.equal(await p.locator('.entry.out').count(),[0,1,2,2,3][j])
    if(j===3)await shot('last')
    await click('advance')
  }
  assert.equal(await text('#count'),'3')
  for(let [q,n] of [[11503,0],[163,2],[1621,1],[11502,1],[162,3]]){
    await click('q'+q);assert.equal(await text('#count'),String(n))
  }
  await p.locator('[data-go="1"]').click()
  assert.equal(await text('#agree'),'2 / 2 pass')
  await shot('pair')
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    await click('choose0'+i);await click('choose1'+j)
    assert.equal(await text('#agree'),Number(i===2)+Number(j===0)+' / 2 pass')
  }
  await click('together')
  for(let i=0;i<3;i++){
    await click('choose'+(i%2)+i)
    for(let x=0;x<2;x++)assert.equal(await p.getAttribute('#choose'+x+i,'aria-pressed'),'true')
    assert.ok((await text('#agree'))!=='2 / 2 pass')
  }
  await click('restart')
  await pane(2)
  for(let [j,n,v,pow,got] of [[0,1381,11503,10441,7159],[1,31,163,62,138],[2,250,1621,5,945]]){
    await click('br'+j)
    assert.equal(await text('#readStatus'),'Pass')
    await slide('primeSlider',0)
    assert.equal(await text('#readingAt'),'Prime 17')
    await click('verify')
    assert.equal(await text('#readStatus'),'Fail')
    assert.equal(await text('#powRes'),pow.toLocaleString('en-US'))
    assert.equal(await text('#countRes'),got.toLocaleString('en-US'))
    assert.match(await text('#cert'),new RegExp(n.toLocaleString('en-US')+' matching'))
    assert.equal(await text('#readingAt'),'Prime '+v.toLocaleString('en-US'))
    if(j===0)await shot('inspect')
    await click('before');assert.equal(await text('#readStatus'),'Pass')
  }
  for(let i=0;i<19;i++)await click('check'+i)
  assert.equal(await text('#gate'),'11,503 · 0 left')
  await click('prevGate');assert.equal(await text('#gate'),'10,651 · 1 left')
  await click('nextGate');await click('br0')
  for(let w of [900,768,375,320]){
    await p.setViewportSize({width:w,height:840})
    for(let i=0;i<=2;i++){
      await pane(i)
      if(i===0)await click('q11502')
      if(i===1)await click('together')
      if(i===2){await click('verify');await p.locator('#moreMath summary').click()}
      if(w===375)await shot('phone'+i)
      await fit()
    }
  }
  await pane(1);await p.reload();assert.ok(await p.isVisible('#p1'))
  console.log('PASS offline, 11503 direct rows, five prefix states, nine separate and three shared choices, three exact records, 19 table steps, five widths, hash route')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
