// Optional. Node, Playwright and a local Chrome. No network or CDNs.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const path=require('node:path')
const {readFileSync}=require('node:fs')
const assert=require('node:assert/strict')
const data=JSON.parse(readFileSync(path.join(__dirname,'readings.json'),'utf8'))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true})
  const errors=[]
  p.on('pageerror',e=>errors.push(String(e)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  p.setDefaultTimeout(4500)
  await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  assert.deepEqual(errors,[])
  const g=await p.evaluate(()=>({
   deadlines:Array.from({length:48},(_,i)=>search(i+2).at(-1).h),
   levels:Array.from({length:512},(_,i)=>misses(i+1).length),
   cases:Array.from({length:17},(_,i)=>loadCases(i+2))
  }))
  const direct=await p.evaluate(()=>[2,3,16,17,19,35,49].flatMap(t=>[2,3,4,8].map(q=>ahead(t,q))))
  const fixture=JSON.parse(require('node:child_process').execFileSync(
    process.env.PYTHON||(process.platform==='win32'?'python':'python3'),
    ['-B',path.join(__dirname,'online.py'),'--fixtures'],{encoding:'utf8'}))
  assert.deepEqual(direct,fixture)
  console.log('Matched 28 complete forward runs with exact payments.')
  assert.deepEqual(g.deadlines,data.first.slice(1))
  assert.deepEqual(g.levels,data.misses)
  assert.deepEqual(g.cases,data.loads)
  console.log('Matched 48 searches, 512 dial counts and 17 load distributions to Python.')
  const shown=async id=>p.locator('#'+id).textContent()
  for(const width of [320,375,780,900,1120]){
   await p.setViewportSize({width,height:900})
   await p.selectOption('#turns','17')
   await p.getByRole('button',{name:/Gap 18,/}).click()
   assert.equal(await shown('old'),'1/9')
   assert.equal(await shown('now'),'2/18')
   assert.match(await shown('bill'),/262,145/)
   await p.getByRole('button',{name:/Gap 19,/}).click()
   assert.equal(await shown('difference'),'Distance  1/342')
   assert.equal(await shown('old'),'17/18')
   assert.equal(await shown('now'),'18/19')
   await p.click('#seeds button[value="2"]')
   assert.equal(await shown('finalGap'),'19')
   assert.equal(await shown('rest'),'0')
   await p.click('#seeds button[value="4"]')
   assert.equal(await shown('rest'),'1/2')
   await p.click('#trial18')
   assert.equal(await shown('zeroLabel'),'1/9 = 2/18')
   assert.match(await shown('oneMiss'),/Every eligible/)
   await p.click('#trial19')
   assert.equal(await shown('oneLabel'),'1/10 = 2/20')
   assert.match(await shown('zeroMiss'),/Every eligible/)
   await p.click('#keys button:text-is("165")')
   assert.match(await shown('miss'),/All 170/)
   await p.click('#keys button:text-is("166")')
   assert.match(await shown('miss'),/^2 of/)
   await p.click('#keys button:text-is("256")')
   assert.equal(await shown('qline'),'Bin 80 → 80')
   await p.click('#quick button:text-is("17")')
   assert.match(await shown('left'),/^9 /)
   await p.focus('#freeze');await p.keyboard.press('ArrowLeft')
   assert.match(await shown('left'),/^5 /)
   if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,'pace-'+width+'.png'),fullPage:true})
   for(const t of [2,19,24,48,49]){
    await p.selectOption('#turns',String(t))
    assert.match(await shown('bill'),new RegExp('gap '+data.first[t-1]+'[.]'))
    assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
   }
  }
  assert.deepEqual(errors,[])
  console.log('Interactive controls and keyboard, 320, 375, 780, 900 and 1120 pixels. No remote requests.')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
