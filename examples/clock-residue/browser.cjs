// Run with Node, Playwright and Chrome. All page checks run offline.
const assert=require('node:assert/strict')
const {chromium}=require('playwright')
const path=require('node:path')
const {pathToFileURL}=require('node:url')

async function main(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.setDefaultTimeout(4000)
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const ratio=async()=> (await page.textContent('#ratio')).replaceAll(',','')
  const match=async()=> (await page.getAttribute('#verdict','data-match'))==='true'
  assert.equal(await page.locator('#points button').count(),137)
  assert.equal(await ratio(),'17 / 65536')
  const stats=await page.evaluate(()=>{
    const table=new Map()
    for(let code=0;code<65536;code++){
      let last=0,changes=0,prior=0
      for(let j=1;j<=16;j++){
        const bit=code>>(j-1)&1
        if(bit!==prior){last=j;changes++}
        prior=bit
      }
      const key=last+':'+changes
      table.set(key,(table.get(key)||0)+1)
    }
    for(const p of cells){
      if(table.get(p.r+':'+p.f)!==p.b)throw Error('weight mismatch')
      const start=p.state
      for(let i=0;i<3;i++)p.x.click()
      if(start!==p.state)throw Error('cycle mismatch')
    }
    return table.size
  })
  assert.equal(stats,137)
  for(const width of [1120,375,320]){
   await page.setViewportSize({width,height:840})
   for(const [button,expect] of [
     ['fitA','176 / 4889'],['fitB','343 / 9528'],
     ['fit17','1751763133921230848 / 48661191875666868481']]){
      await page.click('#'+button)
      assert.equal(await ratio(),expect)
      assert.ok(await match())
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
      if(button==='fit17'){
        assert.equal((await page.textContent('#signs')).split('both directions').length,3)
        assert.ok(await page.isDisabled('#putback'))
        await page.selectOption('#kind','2')
        assert.ok(!await match())
      }else{
        assert.equal(await page.textContent('#chosen'),'6')
        await page.click('#putback')
        assert.equal(await page.textContent('#chosen'),'137')
        assert.ok(!await match())
      }
      await page.selectOption('#kind','0')
      assert.ok(!await match())
    }
    await page.click('#none')
    assert.equal(await page.textContent('#answer'),'No sample')
    await page.locator('[data-id="0"]').click()
    await page.keyboard.press('ArrowRight')
    await page.keyboard.press('Space')
    assert.equal(await ratio(),'0 / 2')
  }
  assert.deepEqual(errors,[])
  console.log('PASS. All 137 binary cell weights, 411 cell edits, three fits, unfiltering, alternative alphabets, keyboard and widths 320/375/1120.')
 }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
