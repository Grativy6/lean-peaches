'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'seventeen-check.json'),html=path.join(__dirname,'seventeen.html')
const saved=JSON.parse(fs.readFileSync(source))
const prior=JSON.parse(fs.readFileSync(path.join(root,'duo-check.json')))
for(const [f,h] of Object.entries(saved.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,391,490,560,660,661,740,775,776,820,960,1152]
const fmt=x=>BigInt(x).toLocaleString('en-US')
const full=new Map(saved.ledger.map(r=>[r[0],r[1]]))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  assert.equal(await page.textContent('#first'),fmt(saved.twin))
  assert.equal(await page.textContent('#digits'),BigInt(saved.twin).toString(2).padStart(83,'0'))
  assert.equal(await page.locator('#reference li').count(),44)
  for(let j=0n;j<44n;j++){
   const k=(BigInt(saved.twin)+j).toString()
   assert.equal(full.get(k),k)
  }
  let certified=0
  for(const [j,s,k,p,child] of saved.extensions){
   const last=child||p
   const fee=1+last[0]-last[1]-last[2]
   const label=full.has(k)
   await page.click('[data-j="'+j+'"]')
   assert.equal(await page.textContent('#current'),fmt(s))
   assert.equal(await page.textContent('#allow'),fmt(k))
   assert.equal(await page.textContent('#label'),label?'Distinct roots':'Upper bound on roots')
   assert.equal(await page.textContent('#roots'),(label?'':'≤ ')+fmt(BigInt(k)-BigInt(fee)))
   if(label){
    assert.equal(BigInt(full.get(k))+BigInt(fee),BigInt(k))
    certified++
   }
   assert.equal(await page.locator('#position li.rest').count(),43)
   assert.equal(await page.locator('#position li.loss').count(),fee===2?1:0)
   assert.equal(await page.textContent('#position .mark'),'17')
   assert.equal(BigInt(s)%(1n<<83n),BigInt(saved.twin))
   assert.ok(prior.words.some(([e,u])=>BigInt(s)%(1n<<BigInt(e))===BigInt(u)))
   assert.ok(prior.late.every(([u,d])=>!d||BigInt(s)%(1n<<77n)!==BigInt(u)))
   assert.equal(await page.getAttribute('[data-j="'+j+'"]','aria-pressed'),'true')
   await page.click('#flip')
   assert.equal(await page.textContent('#allow'),fmt(BigInt(k)^(1n<<138n)))
   await page.keyboard.press('Enter')
   assert.equal(await page.textContent('#allow'),fmt(k))
  }
  assert.equal(certified,3)
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   await page.click('#details summary')
   for(const slot of [0,1,5,7]){
    await page.click('[data-j="'+slot+'"]')
    const spill=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll('button,.cards,.card,.tag,.id,.num,.desk,.line,.probe,#choices,.track,details')].filter(x=>x.clientWidth&&x.scrollWidth>x.clientWidth+1).map(x=>x.id||x.className||x.nodeName))
    assert.deepEqual(spill,[],width+' '+slot)
   }
   await page.click('#details summary')
   await page.click(width===820?'#wall':'#record')
   await page.evaluate(()=>{document.activeElement.blur();scrollTo(0,0)})
   await page.mouse.move(0,0)
   if(process.argv[2]&&[340,820,1152].includes(width)){
    const out=path.join(process.argv[2],width+'.png')
    const shot=await page.screenshot({fullPage:true})
    if(fs.existsSync(out))assert.ok(fs.readFileSync(out).equals(shot),'changed '+out)
    else fs.writeFileSync(out,shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 44 reference counts, 8 extensions, 3 exact and 5 bounded larger counts, all 8 bit flips, earlier screen, '+widths.length+' widths, keyboard, offline.')
  const files=[html,__filename,source,path.join(root,'duo-check.json'),path.join(__dirname,'seventeen.py'),path.join(__dirname,'seventeen_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
