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
  const snap=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  assert.equal(await text('#earned'),'8 guaranteed bits')
  assert.equal(await text('#pred'),'495');assert.equal(await text('#act'),'239')
  assert.equal(await text('#route'),'No step qualifies.')
  await snap('two')
  await p.click('#p42');assert.equal(await text('#pred'),'322');assert.equal(await text('#act'),'1,346')
  await p.click('#p7');assert.equal(await text('#route'),'Step 1, then every 4 steps.')
  await p.click('#p3');assert.match(await text('#future'),/Steps 0 and 2/)
  await p.click('#p17');await p.locator('#t').press('ArrowLeft')
  assert.equal(await text('#steps'),'1');assert.equal(await text('#pred'),await text('#act'))
  await p.click('#million');await snap('third')
  const joint=async()=>{
   assert.equal(await text('#b17'),'Pass')
   assert.equal(await text('#b7'),'Fail');assert.match(await text('#q7'),/gives 17,/)
   assert.equal(await text('#hnum'),'585')
   assert.equal(await text('#branches .good'),'1101')
  }
  await joint()
  await p.click('#before');assert.equal(await text('#b17'),'Fail')
  await p.click('#after');await joint()
  await p.locator('#branches button').nth(12).click()
  assert.equal(await text('#b17'),'Fail')
  await p.click('#solo');await joint()
  const data=await p.evaluate(()=>rows)
  const fs=require('node:fs'),file=path.join(__dirname,'positions.txt')
  assert.deepEqual(data,fs.readFileSync(file,'utf8').trim().split(/\r?\n/).map(x=>x.split(' ').map(Number)))
  const checks=await p.evaluate(()=>{
    const kept=[], common=[]
    for(let h=0;h<=585;h++)for(let i=0;i<16;i++){
      const a=small(i,h,17),b=small(i,h,7)
      if(a.ok)kept.push([i,h,a.y,b.y])
      if(a.ok&&b.ok)common.push([i,h])
    }
    let ctr=0
    for(let k=2;k<=63;k++)for(let a=0;a<=7;a++)for(const r of [0,7,17,42,87,100000]){
      const {x,y,M,q,s}=model(k,r,a,0)
      for(const t of [0,1,2,3,7,17,42,64,...(s.live?[s.u,s.u+s.rate]:[])]){
        const actual=count(r+t*q,k)
        if((x+BigInt(t)*(y-x)-actual)%M!==0n)throw Error('wrong forecast')
        if((actual%M===0n)!==(s.live&&t%s.rate===s.u))throw Error('lost class')
        if(t===2&&(k&(k-1))===0&&(x+2n*(y-x)-actual)%(2n*M)===0n)throw Error('no flip')
        ctr++
      }
    }
    return {kept,common,ctr}
  })
  assert.deepEqual(checks.kept,[[13,585,2048,17]])
  assert.deepEqual(checks.common,[])
  console.log(checks)
  await p.setViewportSize({width:390,height:844});await p.evaluate(()=>scrollTo(0,0));await snap('third-phone')
  await p.click('#reset');await p.evaluate(()=>scrollTo(0,0));await snap('two-phone')
  for(const w of [320,360,390,600,755,940,1120]){
    await p.setViewportSize({width:w,height:850})
    await p.evaluate(()=>pick(63,100000,7,64))
    for(const [id,details] of [['predict','#small details'],['million','#long details']]){
      await p.click('#'+id)
      await p.locator(details+' summary').click()
      const size=await p.evaluate(()=>({w:innerWidth,doc:document.documentElement.scrollWidth,cut:Array.from(document.querySelectorAll('.tape,.signal,.tape b,.branches,.branches button,.signal section,.signal b')).filter(e=>e.scrollWidth>e.clientWidth+1).map(e=>[e.id,e.tagName,e.scrollWidth,e.clientWidth])}))
      assert(size.doc<=size.w&&!size.cut.length,JSON.stringify(size))
      await p.locator(details+' summary').click()
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS controls, all 9376 candidates, prediction and step filters, seven widths, no external requests')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
