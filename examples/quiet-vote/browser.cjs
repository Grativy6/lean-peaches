const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
async function test(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.on('pageerror',e=>errors.push(e.message))
  page.setDefaultTimeout(3500)
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  assert.equal(await page.isVisible('#fit'),false)
  await page.click('#external summary')
  for(const width of [1120,375,320]){
   await page.setViewportSize({width,height:840})
   for(let h=17;h<=25;h++){
    await page.evaluate(h=>{
      const x=document.getElementById('deadline')
      x.value=h
      x.dispatchEvent(new Event('input'))
    },h)
    const count=2**(h-1)+1
    assert.equal((await page.textContent('#total')).replaceAll(',',''),String(count))
    assert.equal(await page.textContent('#ppm'),(1000000/count).toFixed(7))
    assert.equal(await page.textContent('#a'),(100*(count-1)/count).toFixed(6)+'%')
    assert.equal(await page.textContent('#b'),(50*(count-1)/count).toFixed(6)+'%')
    for(const x of ['quiet','early']){
      await page.click('#'+x)
      assert.equal(await page.locator('#status.ok').count(),Number(h===19&&x==='quiet'))
      assert.equal(await page.textContent('.extra b'),String((count-1)/65536+1))
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    }
   }
   await page.click('#start')
   assert.equal(await page.textContent('#fit'),'137.035999160770')
   await page.click('#earlier')
   assert.equal(await page.inputValue('#deadline'),'18')
   await page.click('#later')
   assert.equal(await page.inputValue('#deadline'),'19')
  }
  assert.deepEqual(errors,[])
  console.log('PASS. 54 deadline, owner and width combinations. Offline, reset and comparison checks passed.')
 }finally{await browser.close()}
}
test().catch(e=>{console.error(e);process.exitCode=1})
