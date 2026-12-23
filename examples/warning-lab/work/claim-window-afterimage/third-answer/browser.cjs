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

  const ties=()=>p.locator('line.tie').count()
  for (const width of [1140,375,320]){
    await p.setViewportSize({width,height:940})
    await p.reload()
    assert.equal(await ties(),1)
    await fit()
    if(width===1140)await shot('triangle')
    for(const [mode,base,wins] of [['binary',2,0],['ternary',3,6]]){
      await p.click('#'+mode)
      const actual=await p.evaluate(base=>{
        let wins=0
        for(let mask=0;mask<base**3;mask++){
          const tags=[]
          for(let j=0;j<3;j++){
            const v=Math.floor(mask/(base**j))%base,b=document.querySelector('#x'+(j+9))
            for(let i=0;i<base&&+b.dataset.value!==v;i++)b.click()
            if(+b.dataset.value!==v)throw Error('stuck')
            tags.push(v)
          }
          if(!document.querySelector('line.tie'))wins++
          if((new Set(tags).size===3)!==(!document.querySelector('line.tie')))throw Error('wrong split')
        }
        return wins
      },base)
      assert.equal(actual,wins)
    }
    await p.click('#own')
    assert.equal(await ties(),0)
    assert.equal(await p.locator('.tri button:disabled').count(),3)
    await fit()
    if(width===375)await shot('triangle-phone')
    console.log('PASS',width,'eight binary and 27 ternary arrangements, alternative rule')
  }
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
