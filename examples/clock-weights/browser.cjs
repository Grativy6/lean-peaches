const {chromium}=require('playwright')
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')

async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.on('pageerror',e=>errors.push(e.message))
  page.setDefaultTimeout(4000)
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const cases=await page.evaluate(()=>{
    let cases=0
    const close=(x,y)=>{if(Math.abs(x-y)>1e-12)throw Error('mismatch')}
    for(const opt of el('mode').options)for(const pct of [0,1,25,50,99,100])
      for(const opt2 of el('ahead').options){
        el('mode').value=opt.value
        el('share').value=pct
        el('ahead').value=opt2.value
        draw()
        const d=+opt2.value
        const v=model(opt.value,pct/100,d)
        close(v.rows.reduce((s,p)=>s+p.all,0),1)
        if(v.rate){
          close(v.rows.reduce((s,p)=>s+p.selected,0),1)
          if(!v.bad) for(const [i,x] of v.rows.entries())close(x.selected,F[i])
          if(v.bad&&v.rows[15].selected<=F[15])throw Error('lost the rhythm')
        }else if(el('after').value!=='Undefined')throw Error('empty group')
        if(el('chart').children.length!==17)throw Error('chart')
        cases++
      }
    return cases
  })
  assert.equal(cases,720)
  for(const width of [1120,760,510,375,320]){
    await page.setViewportSize({width,height:860})
    for(const [name,next,quiet] of [['0','25%','0.001526%'],['8','25%','0.001526%'],
      ['fair','50%','0.001526%'],['17','75%','0.001526%'],['beat','75%','0.000509%']]){
      await page.click('[data-choice="'+name+'"]')
      assert.equal(await page.inputValue('#ahead'),'1')
      assert.equal(await page.textContent('#go'),next)
      assert.equal(await page.textContent('#after'),quiet)
      await page.locator('#chart button').nth(9).click()
      assert.match(await page.textContent('#detail'),/Turn 9 /)
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS. 720 settings and 25 preset/width tests. Controls, empty conditioning and offline behavior checked.')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
