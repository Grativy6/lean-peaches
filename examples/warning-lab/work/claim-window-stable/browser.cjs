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
  const pic=async file=>{if(dir)await p.screenshot({path:path.join(dir,file+'.png'),fullPage:true})}
  const check=async()=>{
   const fields=['n','n0','n1','old','p0','p1','c0','c1','c2']
   assert.deepEqual(await Promise.all(fields.map(k=>text('#'+k))),['124','60','188','7 private bits','6 private bits','8 private bits','29','2','93'])
  }
  await check();await pic('fourteen')
  await p.locator('[data-label="0"]').click();assert.match(await text('#a0'),/Bit 0/);assert.match(await text('#a1'),/Bit 0/)
  await p.locator('[data-label="2"]').click();assert.match(await text('#a0'),/Bit 1/);assert.match(await text('#a1'),/Bit 1/)
  await p.locator('#rank').press('ArrowRight');assert.equal(await text('#place'),'2 / 93')
  await p.click('#three');assert.equal(await text('#total'),'17')
  await p.click('#seven');assert.equal(await text('#total'),'167')
  await p.click('#eighteen');assert.equal(await text('#total'),'168')
  await p.selectOption('#k','11');await p.locator('#b').press('End')
  assert.equal(await text('#n'),'2,160')
  const result=await p.evaluate(()=>{
    let panels=0,tested=0
    for(const [k,d,t,answer] of confirmed){
      let all=levels(k),z=k.toString(2).split('0').length-1
      for(let b=1;b<=16;b++){
       const {n,l,m,h,down,up,groups,p}=all[b]
       if(n!==l+m+h||m!==2**z||down+up!==2*n||down!==2*l+m||up!==2*h+m)throw Error('transfer')
       if(b>=d&&n!==answer)throw Error('threshold')
       if(b+1===d&&n===answer)throw Error('early threshold')
       if(cost(down)>cost(n)+1||cost(up)>cost(n)+1||Math.max(cost(down),cost(up))<cost(n))throw Error('price')
       for(let group of groups)for(let {r,a,c} of group){
         if((a!==0&&a!==2**b)||(c!==0&&c!==2**b)||r>=p)throw Error('invalid extension')
         tested++
       }
       panels++
      }
    }
    return {panels,tested}
  })
  console.log(result)
  await p.click('#reset');await check();await p.setViewportSize({width:390,height:875})
  await p.evaluate(()=>scrollTo(0,0));await pic('phone')
  for(let w of [320,360,390,600,735,950,1120]){
    await p.setViewportSize({width:w,height:890})
    await p.evaluate(()=>preset(11,16))
    await p.locator('[data-label="2"]').click()
    await p.locator('#rank').press('End')
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    assert(await p.evaluate(()=>document.querySelectorAll('.cloud .pick').length===1))
  }
  await p.locator('summary').click();assert(await p.locator('.prose').isVisible())
  assert.deepEqual(errors,[])
  console.log('PASS both prices, group navigation, thresholds, 7 widths and offline operation')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
