// Optional offline replay with Chrome, Playwright and Python 3.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const {execFileSync}=require('node:child_process')
const path=require('node:path')
const assert=require('node:assert/strict')

async function main(){
 const cases=JSON.parse(execFileSync(process.env.PYTHON||(process.platform==='win32'?'python':'python3'),
   ['-B',path.join(__dirname,'control.py'),'browser'],{encoding:'utf8'}))
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.setDefaultTimeout(4500)
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  const count=await page.evaluate(rows=>{
    function need(p,msg){if(!p)throw Error(msg)}
    let checked=0
    for(const [k,n,id,total,c] of rows){
      need(width(Math.ceil(n/2),k,n)===total,'population')
      const f=decode(k,n,id),s=arrange(f,n),b=bounds(k,n)
      need(c.every((x,i)=>n+1-x===f[i]),'unranking')
      need(number(f)===id&&number(tally(k,s))===id,'rank')
      need(s.every((x,i)=>!i||s[i-1]!==x),'adjacent repeats')
      const a=build(k,s),r=build(k,reverse(s))
      need(Math.min(a.size,r.size)<=b.free,'free order')
      need(build(k,worst(k,n)).size===b.ordered,'fixed order')
      for(const [seq,layout] of [[s,a],[reverse(s),r]]){
        const all=new Set(layout.blocks.flat())
        need(all.size===b.compact,'distinct count')
        need(layout.size===Math.max(...all)+1,'address size')
        need(layout.size<=b.ordered,'order bound')
        need(c.every((x,i)=>[...all].filter(j=>j%k===i).length===x),'agreement')
        for(const [i,block] of layout.blocks.entries()){
          need(block.length===k&&new Set(block.map(x=>x%k)).size===k,'permutation')
          if(i>0)need(layout.blocks[i-1].at(-1)===block[0]&&block[0]%k===seq[i-1],'overlap')
        }
        // Every slot can be the actual final record. Carry the set of
        // addresses forward through every request, holding on repeats.
        let reachable=new Set(layout.blocks[0])
        for(const block of layout.blocks.slice(1)){
          const after=new Set()
          for(const z of reachable)for(const x of block){
            const y=z%k===x%k?z:x
            need(z<=y,'monotone')
            after.add(y)
          }
          reachable=after
        }
        need(reachable.size===all.size&&[...all].every(x=>reachable.has(x)),'actual visits')
        checked++
      }
    }
    return checked
  },cases)
  console.log(cases.length,'numbered agreements and',count,'full address sets passed.')
  for(const width of [1120,375,320]){
    await page.setViewportSize({width,height:820})
    await page.click('#worst')
    const check=async()=>{
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    }
    await check()
    assert.equal(await page.textContent('#now b'),'529')
    const id=await page.inputValue('#token')
    await page.click('#back')
    assert.equal(await page.inputValue('#token'),id)
    assert.equal(await page.textContent('#now b'),'321')
    await page.click('#prev')
    await page.click('#next')
    await page.click('#friends')
    assert.equal(await page.inputValue('#token'),'452')
    assert.equal(await page.textContent('#now b'),'423')
    await check()
    await page.click('#shared button:nth-child(4)')
    assert.equal(await page.locator('.cell.marked').count(),2)
    assert.match(await page.textContent('#caption'),/turn 4/)
    if(process.env.PREVIEW_DIR)await page.screenshot({path:path.join(process.env.PREVIEW_DIR,'caps-'+width+'.png'),fullPage:true})
    await page.click('#crowd')
    assert.equal(await page.isVisible('#live'),false)
    await check()
    await page.click('#up')
    assert.equal(await page.isVisible('#live'),true)
    await page.click('#down')
    await page.click('#clear')
    await page.fill('#token','596912721')
    await page.click('#apply')
    assert.match(await page.textContent('#help'),/whole number/)
    await page.fill('#token','596912720')
    await page.click('#apply')
    await page.click('#another')
    assert.equal(await page.inputValue('#token'),'0')
    await page.click('#labels button:first-child')
    await page.click('#down')
    assert.equal(await page.textContent('#value'),'16')
    await check()
  }
  await page.selectOption('#k','4')
  await page.selectOption('#m','2')
  assert.equal(await page.textContent('#now b'),'10')
  assert.deepEqual(errors,[])
  console.log('Offline reversal, caps, controls, ID endpoints and widths 320, 375, 1120 passed.')
 }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
