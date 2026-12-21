// Optional external regression with Playwright, Chrome and Python 3.
// Use PYTHON for a non-default interpreter and PREVIEW_DIR to save screenshots.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const {execFileSync}=require('node:child_process')
const {createHash}=require('node:crypto')
const {readFileSync}=require('node:fs')
const path=require('node:path')
const assert=require('node:assert/strict')

async function main(){
 const inputs=execFileSync(process.env.PYTHON||(process.platform==='win32'?'python':'python3'),
  ['-B',path.join(__dirname,'control.py'),'cases'],{encoding:'utf8'}).trimEnd().split(/\r?\n/)
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try {
  const page=await browser.newPage({offline:true,viewport:{width:1050,height:880}})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.setDefaultTimeout(3500)
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const data=await page.evaluate(inputs=>inputs.map(line=>{
   const [w,frozen,jump]=line.split('|')
   return receipt(w,+frozen,+jump)
  }),inputs)
  const digest=createHash('sha256').update(data.join('\n')+'\n').digest('hex')
  assert.equal(digest,readFileSync(path.join(__dirname,'checks','grid.sha256'),'utf8').trim())
  console.log(inputs.length,'browser policies agree with the Lean grid.')
  const stats=await page.evaluate(()=>{
    const check=(p,label)=>{if(!p)throw new Error(label)}
    let decisions=0,assisted=0
    for(let j=2;j<=8;j++){
      jump=j
      for(const d of [1,3,17,42,1000]){
        el('repeat').value=d;fresh()
        const w='01'+'0'.repeat(2*j)+'101'
        const M=machine(w,false,j)
        check(el('rail').children.length===w.length,'track')
        const common='00'+'1'.repeat(d)
        for(const i of M.moves[0][0]){
          el('rail').children[i].click()
          const passes=buttons('#out article').map(x=>x.dataset.pass)
          check(passes.join()===(i===0?'true,false':'false,true'),'first move')
          decisions++
        }
        el('bit').click()
        check(buttons('#out article[data-pass=true]').length===2,'bit')
        for(const t of [0,1]){
          const word=common+endings[t],list=signal(M,!!t,word)
          check(list.length===word.length&&list[0]===(t?j:0),'initial instruction')
          check(list.every((x,i)=>M.moves[i?list[i-1]:0][word[i]].includes(x)),'advice path')
          assisted++
        }
      }
    }
    jump=6;el('repeat').value=17;fresh()
    return [decisions,assisted]
  })
  console.log(stats[0],'first moves and',stats[1],'complete assisted paths checked.')
  await page.locator('#bit').click()
  assert.match(await page.locator('#score').textContent(),/2 of 2/)
  for(const width of [1120,375,320]){
    await page.setViewportSize({width,height:800})
    for(const tab of ['start','bench']){
      await page.locator('[data-page='+tab+']').click()
      await page.locator('#'+tab).waitFor({state:'visible'})
      if(tab==='bench'){
        await page.locator('#policy').evaluate(x=>x.open=true)
        for(let k=0;k<6;k++){
          await page.locator('[data-p="'+k+'"]').click()
          assert.match(await page.locator('#verdict').textContent(),/^No universal/)
          assert.match(await page.locator('#testout').textContent(),/^Fits/)
        }
        await page.locator('[data-p="1"]').click()
        await page.selectOption('#jump','7')
        assert.match(await page.locator('#verdict').textContent(),/^One live/)
      }
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
      if(process.env.PREVIEW_DIR)await page.screenshot({path:path.join(process.env.PREVIEW_DIR,'track-'+tab+'-'+width+'.png'),fullPage:true})
    }
  }
  await page.fill('#marks','0')
  await page.fill('#word','1')
  assert.match(await page.locator('#testout').textContent(),/No route/)
  await page.locator('#switches button').click()
  assert.match(await page.locator('#testout').textContent(),/^Fits/)
  await page.fill('#marks','0019')
  assert.equal(await page.locator('#marks').getAttribute('aria-invalid'),'true')
  await page.locator('[data-p="0"]').click()
  await page.locator('#frozen').check()
  assert.match(await page.locator('#verdict').textContent(),/^One live/)
  assert.deepEqual(errors,[])
  console.log('Offline controls and widths 320, 375, 1120 passed.')
 }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
