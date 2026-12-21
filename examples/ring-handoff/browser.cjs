// Optional independent UI regression. Node, Python 3, Playwright and Chrome.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const {execFileSync}=require('node:child_process')
const {createHash}=require('node:crypto')
const {readFileSync}=require('node:fs')
const path=require('node:path')
const assert=require('node:assert/strict')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 const get=name=>readFileSync(path.join(__dirname,name),'utf8')
 try{
   const page=await browser.newPage({offline:true})
   const errors=[]
   page.on('pageerror',e=>errors.push(e.message))
   page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
   page.setDefaultTimeout(5000)
   await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
   assert.deepEqual(await page.evaluate(()=>records),JSON.parse(get('census.json')))
   const seq=execFileSync(process.env.PYTHON||(process.platform==='win32'?'python':'python3'),
     ['-B',path.join(__dirname,'control.py'),'--sample'],{encoding:'utf8'}).trimEnd().split(/\r?\n/)
   const actual=await page.evaluate(words=>words.map(s=>{
     const w=[+s.at(-1),...[...s.slice(0,-1)].map(Number)],x=scan(w,0)
     const list=x.offsets
     for(const [i,v] of w.entries()){
       if(!v)continue
       if(scan(w,i).positions.sort((a,b)=>a-b).join()!==list.join())
         throw Error('inconsistent positions on '+s)
     }
     return [s,w.reduce((a,b)=>a+b,0),list.length===1?list[0]:'-',list.join(',')].join('|')
   }),seq)
   const digest=createHash('sha256').update(actual.join('\n')+'\n').digest('hex')
   assert.equal(digest,get('checks/cases.sha256').trim())
   console.log(actual.length,'matches to Lean sample with physical invariance under all legal roots.')
   const n=await page.evaluate(()=>{
     let n=0
     const pageScroll=Element.prototype.scrollIntoView
     Element.prototype.scrollIntoView=()=>{}
     try{
       for(const table of records){
         el('count').value=table.h
         el('count').dispatchEvent(new Event('change'))
         for(const row of table.rows){
           el('rail').children[row.f-1].click()
           if(scan(bits,0).positions.length!==row.ties)throw Error('worst case')
           if(!el('rail').children[row.f-1].matches('[aria-pressed=true]'))throw Error('count')
           if(!el('price').textContent.includes(row.price===null?'tie':'message'))throw Error('price')
           n++
         }
       }
     }finally{Element.prototype.scrollIntoView=pageScroll}
     return n
   })
   assert.equal(n,171)
   console.log(n,'worst-case inputs matched on the displayed count slices.')
   for(const width of [1120,740,375,320]){
     await page.setViewportSize({width,height:850})
     await page.click('#case17')
     assert.match(await page.textContent('#result'),/No mixed/)
     await page.click('#case18')
     assert.equal(await page.textContent('#bad'),'283')
     assert.equal(await page.textContent('#aOut'),'9 tied')
     await page.check('#pin')
     assert.match(await page.textContent('#result'),/shortcut fails/)
     assert.equal(await page.textContent('#aOut'),'Gap 18')
     assert.equal(await page.textContent('#bOut'),'Gap 2')
     await page.click('#fix')
     assert.match(await page.textContent('#result'),/Agreement/)
     await page.click('#case19')
     assert.equal(await page.textContent('#bad'),'0')
     assert.equal(await page.textContent('#aOut'),'Gap 16')
     for(let i=0;i<9;i++){
       await page.click('#step')
       assert.equal(await page.textContent('#bOut'),'Gap 16')
     }
     assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
     await page.click('#hole')
     assert.match(await page.textContent('#price'),/18 possible messages.*5 bits/)
     await page.click('#zero')
     assert.match(await page.textContent('#price'),/1 possible message.*0 bits/)
     const node=page.locator('#ring [data-gap="4"]')
     await node.press('Space')
     assert.equal(await node.getAttribute('aria-pressed'),'true')
     if(process.env.PREVIEW_DIR)await page.screenshot({path:path.join(process.env.PREVIEW_DIR,'seam-'+width+'.png'),fullPage:true})
   }
   assert.deepEqual(errors,[])
   console.log('Checked offline UI, tie breaks, repairs and widths 320, 375, 740 and 1120.')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
