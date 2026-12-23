'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'dyadic-check.json'),html=path.join(__dirname,'dyadic.html')
const records=JSON.parse(fs.readFileSync(source))
for(const [f,h] of Object.entries(records.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,391,440,560,664,665,720,780,781,820,960,1152]
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const stats=await page.evaluate(async()=>{
   const log=[]
   let examples=0,rejected=0,direct=0,local=0
   for(let m=28;m<=4096;m++){
    const {p,L,samples}=experiment(m)
    if(samples[0].y+samples[1].y!==3n*pow(m-6)||samples[0].t===samples[1].t)throw Error('pair')
    for(let j=0;j<2;j++){
     const {pass,y,t,left,cert,rejected:count}=samples[j]
     if(!pass||y%2n!==1n||t!==pow(m-3)+y||left!==t%L||count!==p-3)throw Error('invalid square or scale result')
     if(p>=6&&samples[1-j].left+left!==L)throw Error('complement')
     log.push([m,j,y,+cert].join(' ')+'\n')
     examples++
     rejected+=count
     direct+=+cert
    }
    for(const [a,h] of [[1,2],[1,3],[3,3],[5,4]])for(let y=1;y<=16;y++){
     const power=y&(-y)
     const bits=y.toString(2).length
     const n=9*(2**h)*power*power+2*bits
     const fast=y%2===1&&(h===2||a===3)
     const test=localTest(m,h,a,y)
     if(test.need!==n||test.ok!==(n<=m||fast)||2**test.r!==power||test.l!==bits)throw Error('offset')
     local++
    }
   }
   const data=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(log.join('')))
   return {digest:Array.from(new Uint8Array(data),n=>n.toString(16).padStart(2,'0')).join(''),examples,rejected,direct,local}
  })
  assert.equal(stats.digest,records.pairs.sha256)
  assert.equal(stats.examples,records.pairs.mirrorOffsets)
  assert.equal(stats.rejected,records.pairs.allScaleTests)
  assert.equal(stats.direct,records.pairs.direct)
  assert.equal(stats.local,4069*4*16)
  const set=async v=>{await page.fill('#width',String(v));await page.press('#width','Enter')}
  const read=async()=>page.textContent('#pair')
  for(const ex of records.pairs.examples){
   await set(ex.m)
   assert.deepEqual(await page.evaluate(()=>Array.from(document.querySelectorAll('.case'),x=>
      x.querySelectorAll('.pair-row strong')[2].textContent==='Full counts')),ex.direct)
   for(const val of ex.offsets)assert.ok((await page.textContent('#raw')).includes('y = '+val+'\n')||
      (await page.textContent('#raw')).includes('y = '+val+'t = '))
  }
  const before=await read()
  const bad=['', '27','4097','3e2','-64','+64','64.0','0','062','64x']
  for(const v of bad){
   await set(v)
   assert.equal(await page.getAttribute('#width','aria-invalid'),'true')
   assert.ok(await page.textContent('#message'))
   assert.equal(await read(),before)
  }
  await page.click('#wall')
  assert.equal(await page.textContent('#message'),'')
  await page.click('[data-h="3"][data-a="1"]')
  await page.click('[data-y="1"]')
  await set(73)
  assert.match(await page.textContent('#offsetNote'),/Open under this test/)
  await set(74)
  assert.match(await page.textContent('#offsetNote'),/Both counts are full/)
  await page.click('[data-h="3"][data-a="3"]')
  await page.click('#record')
  assert.match(await page.textContent('#offsetNote'),/odd-offset rule/)
  await page.click('[data-y="2"]')
  assert.match(await page.textContent('#offsetNote'),/Open under this test/)
  await page.click('[data-h="2"]')
  await page.click('[data-y="1"]')
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   await page.click('[data-m="4096"]')
   await page.click('#math summary')
   const failures=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll('figure,.case,.long,.pair-row,.group,button,#offsets')].filter(x=>x.scrollWidth>x.clientWidth+1).map(x=>x.className||x.nodeName))
   assert.deepEqual(failures,[],width+'px')
   await page.click('#math summary')
   await page.click(width===340?'#record':width===820?'[data-m="371"]':'#wall')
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
  console.log('PASS '+stats.examples+' offsets, '+stats.direct+' direct conclusions, '+stats.rejected+' scales, '+stats.local+' local bounds, '+bad.length+' invalid widths, '+widths.length+' screen sizes, offline.')
  const files=[html,__filename,source,path.join(__dirname,'dyadic_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
