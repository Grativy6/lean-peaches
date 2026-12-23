'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'bundle-check.json'),html=path.join(__dirname,'census.html')
const record=JSON.parse(fs.readFileSync(source))
for(const [f,h] of Object.entries(record.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const read=name=>fs.readFileSync(path.join(root,name),'utf8').trim().split(/\r?\n/).map(l=>l.split(/\s+/).map(Number))
const counts=read('counts.txt'),pairs=read('losses.txt'),firsts=new Map(record.first)
const rows=['StripeTable.lean','BlockRows.lean','BlockNeighbors.lean'].flatMap(f=>
 fs.readFileSync(path.join(__dirname,f),'utf8').split(/\r?\n/).filter(l=>/^\s*⟨\d+,/.test(l))
 .map(l=>l.match(/\d+/g).map(Number).slice(0,4)))
const widths=[320,340,390,391,430,550,551,630,735,736,820,870,871,960,1152]
const fmt=n=>n.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const scan=await page.evaluate(()=>{
   const records=[]
   for(let k=2;k<=2048;k++){
    census(k)
    const z=$('grid').children[k-2]
    if(+z.dataset.k!==k||z.getAttribute('aria-pressed')!=='true')throw Error('wrong cell')
    records.push([k,$('count').textContent,z.className,$('trace').textContent])
   }
   return {records,classes:[...firsts],blocks}
  })
  assert.deepEqual(scan.classes,record.first)
  assert.deepEqual(scan.blocks,rows)
  assert.equal(scan.records.length,counts.length)
  for(const [k,n] of counts){
   const [id,answer,cl,trace]=scan.records[k-2]
   assert.equal(id,k)
   assert.equal(answer,fmt(n)+' distinct roots')
   assert.equal(cl,record.retained.includes(k)?'rescued':record.extra.includes(k)?'missed':n===k?'clear':'loss')
   if(k>n){
    const [,a,d]=pairs.find(r=>r[0]===k)
    assert.ok(trace.includes('address '+fmt(a)+' at depth '+d+'.'))
   }
  }
  const tests=await page.evaluate(early=>{
   const results=[]
   for(const v of [0n,2n**55n,2n**248n]){
    let blocked=0
    for(let r=0;r<16384;r++){
     const s=v+BigInt(r),res=active(s)
     if(res.r!==r)throw Error('remainder')
     if(res.kind==='blocked'){
      if(!(res.j>=0&&res.j<44))throw Error('offset')
      const k=s+BigInt(res.j)
      if(!blocks.some(([x,e,a,d])=>k%(1n<<BigInt(e))===BigInt(x)&&res.a===a&&res.d===d))throw Error('missing certificate '+r)
      blocked++
     }else if(!firsts.has(r))throw Error('unknown class '+r)
    }
    results.push(blocked)
   }
   for(const [s,j,a,d] of early){
    const q=active(BigInt(s))
    if(q.kind!=='blocked'||q.j!==j||q.a!==a||q.d!==d)throw Error('minimum '+s)
   }
   return results
  },record.earlier)
  assert.ok(tests.every(n=>n>=16378))
  await page.click('[data-jump="59"]')
  await page.focus('[data-k="59"]')
  await page.keyboard.press('ArrowDown')
  assert.equal(await page.inputValue('#allow'),'91')
  await page.keyboard.press('ArrowRight')
  assert.equal(await page.inputValue('#allow'),'92')
  for(const k of [14,29,78,2048]){
   await page.click('[data-k="'+k+'"]')
   assert.equal(await page.inputValue('#allow'),String(k))
   assert.match(await page.textContent('#cursor'),new RegExp(fmt(k)))
  }
  const send=async(id,n)=>{await page.fill('#'+id,String(n));await page.press('#'+id,'Enter')}
  const invalid=['','1','2049','-2','2.0','0x22','3e2','059']
  for(const k of invalid){
   await send('allow',k)
   assert.equal(await page.getAttribute('#allow','aria-invalid'),'true')
   assert.equal(await page.textContent('#count'),'2,048 distinct roots')
  }
  await page.click('#wall')
  for(const [r,k] of firsts){
   await page.click('[data-first="'+k+'"]')
   assert.equal(await page.textContent('#claim'),'All 44 counts are full')
   assert.equal(await page.locator('#strip li.good').count(),44)
   assert.ok((await page.textContent('#tag')).includes(fmt(r)))
  }
  for(const [s,k] of [[47,78],[14255,14286],[22447,22478],[38831,38862],[55215,55246]]){
   await send('start',s)
   assert.equal(await page.textContent('#claim'),'A pair is missing at '+fmt(k))
   assert.equal(await page.locator('#strip li.stop').count(),1)
  }
  const big=(1n<<248n)+12207n
  await send('start',big)
  assert.equal(await page.textContent('#claim'),'This start needs its own check')
  assert.equal(await page.inputValue('#start'),String(big))
  for(const k of ['-1','1.0','03','', '1'.repeat(81)]){
   await send('start',k)
   assert.equal(await page.getAttribute('#start','aria-invalid'),'true')
   assert.equal(await page.textContent('#claim'),'This start needs its own check')
  }
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   for(const [view,n] of [['record',2036],['wall',10n**79n+1n]]){
    await page.click('#'+view)
    await send(view==='record'?'allow':'start',n)
    const spill=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll('.panel,figure,button,form,.group,.finding,#grid,#strip,.ruler')].filter(x=>x.clientWidth&&x.scrollWidth>x.clientWidth+1).map(x=>x.id||x.className||x.nodeName))
    assert.deepEqual(spill,[],width+' '+view)
   }
   if(process.argv[2]&&[340,820,1152].includes(width)){
    if(width===820)await send('start',6063)
    else{await page.click('#record');await page.click(width===340?'[data-jump="2036"]':'[data-jump="59"]')}
    await page.evaluate(()=>{document.activeElement.blur();scrollTo(0,0)})
    await page.mouse.move(0,0)
    const out=path.join(process.argv[2],width+'.png')
    const shot=await page.screenshot({fullPage:true})
    if(fs.existsSync(out))assert.ok(fs.readFileSync(out).equals(shot),'changed '+out)
    else fs.writeFileSync(out,shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+counts.length+' exact counts, '+pairs.length+' loss sites, '+rows.length+' classes, 3 x 16,384 starts, '+record.earlier.length+' prior stops, six minima, 13 invalid entries, keyboard, '+widths.length+' sizes, offline.')
  const files=[html,__filename,source,path.join(__dirname,'bundle_verify.py'),path.join(__dirname,'BlockNeighbors.lean')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
