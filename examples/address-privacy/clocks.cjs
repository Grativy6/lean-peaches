const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const {readFileSync}=require('node:fs')
const path=require('node:path')
const assert=require('node:assert/strict')

async function main(){
 const grid=readFileSync(path.join(__dirname,'checks','points.csv'),'utf8').trim().split(/\r?\n/).map(l=>l.split(',').map(Number))
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  page.setDefaultTimeout(3500)
  await page.goto(pathToFileURL(path.join(__dirname,'clocks.html')).href)
  const stats=await page.evaluate(grid=>{
    function need(test,label){if(!test)throw Error(label)}
    const seen=new Set()
    let total=0n
    for(const [id,r,f,x,y,u,v] of grid){
      need(id===idOf(r,f),'index')
      need(points[id].r===r&&points[id].f===f,'pair')
      need(A[r]===x&&A[f]===y&&B[r]===u&&B[f]===v,'Lean address')
      const size=multiplicity(r,f)
      total+=BigInt(size)*16n**BigInt(f)
      for(let n=0;n<size;n++){
        const w=message(r,f,n)
        need(w.length===17&&w[16]===13&&w.every(a=>a===13||a===15),'word')
        let flips=0,last=0
        for(let j=1;j<w.length;j++)if(w[j]!==w[j-1]){flips++;last=j}
        need(flips===f&&last===r,'clock measure')
        seen.add(w.join(','))
      }
    }
    need(seen.size===65536&&total===17n**16n,'population')
    let views=0
    for(const [key,ordinary,withHints] of [
      ['pair',45,137],['reverse',37,137],['wall',9,17],['change',9,17],
      ['dual',17],['true',137]]){
      el('lens').value=key
      for(const [hint,size] of [[false,ordinary],[true,withHints]]){
        if(size===undefined)continue
        el('extra').checked=hint
        const bills={
          pair:['12870','24859869943085137920','14','65'],
          reverse:['17875','36893488147419103232','15','65'],
          true:['6435','18446744073709551616','13','64']
        }
        const counts=new Map()
        for(const p of points){
          const word=report(p,key,hint)
          counts.set(word,(counts.get(word)||0)+1)
        }
        need(counts.size===size,'distinct reports')
        for(const [i,p] of points.entries()){
          setPoint(i)
          if(!hint&&bills[key]){
            const [a,b]=el('prices').children
            need([a.dataset.maximum,b.dataset.maximum,a.dataset.price,b.dataset.price].join()==bills[key].join(),'bill')
          }
          const z=report(p,key,hint)
          need(+el('total').textContent===size,'counter')
          need(el('record').textContent===z&&+el('same').textContent===counts.get(z),'observation')
          const w=[...el('message').children].map(e=>+e.firstChild.textContent)
          need(w.join(',')===message(p.r,p.f).join(','),'display')
          views++
        }
      }
    }
    return [grid.length,seen.size,total.toString(),views]
  },grid)
  console.log(stats[0],'Lean pairs,',stats[1],'unique binary witnesses,',stats[2],'17-label words by sum and',stats[3],'views.')
  for(const width of [1120,375,320]){
    await page.setViewportSize({width,height:810})
    await page.click('#box')
    const keep=await page.textContent('#record')
    assert.equal(await page.textContent('#same'),'4')
    await page.click('#match')
    assert.equal(await page.textContent('#record'),keep)
    await page.check('#extra')
    assert.equal(await page.textContent('#total'),'137')
    await page.click('#peak')
    assert.match(await page.textContent('#many'),/6,435/)
    const before=await page.textContent('#message')
    const record=await page.textContent('#record')
    await page.click('#different')
    assert.notEqual(await page.textContent('#message'),before)
    assert.equal(await page.textContent('#record'),record)
    await page.selectOption('#lens','change')
    await page.click('#quiet')
    assert.equal(await page.textContent('#same'),'17')
    await page.click('#points [data-id="0"]')
    await page.keyboard.press('ArrowRight')
    assert.equal(await page.textContent('#r'),'1')
    await page.keyboard.press('End')
    assert.equal(await page.textContent('#number'),'137 of 137')
    assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    if(process.env.PREVIEW_DIR){
      await page.click('#box')
      await page.screenshot({path:path.join(process.env.PREVIEW_DIR,'twin-'+width+'.png'),fullPage:true})
    }
  }
  await page.click('header a')
  await page.locator('#token').waitFor({state:'visible'})
  assert.equal(await page.inputValue('#token'),'452')
  assert.deepEqual(errors,[])
  console.log('Offline matching, alternate histories, keyboard, agreement link and phone views passed.')
 }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
