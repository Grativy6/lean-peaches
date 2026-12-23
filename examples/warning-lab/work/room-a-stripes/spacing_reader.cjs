'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'spacing-check.json'),html=path.join(__dirname,'spacing.html')
const control=JSON.parse(fs.readFileSync(source))
for(const [f,h] of Object.entries(control.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,391,480,620,621,650,720,820,830,831,960,1152]
const fmt=n=>n.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const rows=await page.evaluate(()=>data.map(([b,j,c,m],i)=>[start(i),b,j,c,band(b)[0],band(start(i))[1],m,...band(m)]))
  assert.deepEqual(rows,control.rows)
  await page.click('#local summary')
  await page.click('#verify')
  await page.waitForFunction(()=>!document.getElementById('verify').disabled)
  assert.match(await page.textContent('#check'),/Zero remainder.*32 pairs match/)
  await page.click('#local summary')
  const digest=await page.evaluate(async()=>{
   const value=BigInt.asUintN(8388608,await compute())
   const hex=value.toString(16).padStart(2097152,'0')
   const bytes=new Uint8Array(1048576)
   for(let i=0;i<bytes.length;i++)bytes[i]=parseInt(hex.slice(hex.length-2*i-2,hex.length-2*i),16)
   const hash=await crypto.subtle.digest('SHA-256',bytes)
   return Array.from(new Uint8Array(hash),x=>x.toString(16).padStart(2,'0')).join('')
  })
  assert.equal(digest,control.rootLE)
  const set=async v=>{await page.fill('#width',String(v));await page.press('#width','Enter')}
  const seen=[]
  // Use a single browser round trip for all 64 keyboard-equivalent button actions.
  const tests=await page.evaluate(()=>{
   const cases=[]
   for(let i=0;i<data.length;i++){
    const [end,j,c,m]=data[i]
    document.querySelector('[data-i="'+i+'"]').click()
    if(index!==i||current!==start(i))throw Error('button')
    choose(end)
    if(index!==i||$('pane').hidden)throw Error('upper')
    if(i<31){choose(end+1);if(index!==i+1)throw Error('transition');choose(end)}
    for(const [k,id] of ['left','right'].entries()){
     $(id).click()
     const slot=$(id)
     if(slot.querySelector('strong').textContent!=='?'||!$('verdict').classList.contains('gap'))throw Error('hide')
     cases.push([slot.querySelector('small').textContent,$('which').textContent,$('verdict').textContent,$('low').textContent,$('high').textContent])
     $('restore').click()
     if($('verdict').classList.contains('gap')||hidden!==-1||current!==end||slot.querySelector('strong').textContent!==String(k?1-c:c))throw Error('restore')
    }
   }
   return cases
  })
  for(let i=0;i<tests.length;i++){
   const [slot,title,out,low,high]=tests[i]
   const [j,m]=control.removals[i]
   const row=control.rows[Math.floor(i/2)]
   assert.equal(slot,'bit '+fmt(j))
   assert.equal(title,'Removal test at width '+fmt(m))
   assert.equal(low,fmt(row[7]))
   assert.equal(high,fmt(row[8]-1))
   assert.ok(out.includes('no marked '+((row[3]^(i%2))?'one':'zero')))
   seen.push(j)
  }
  assert.equal(new Set(seen).size,64)
  for(const n of [28,63,64,114,115,4097,10016613,12000000]){
   await set(n)
   assert.equal(await page.isVisible('#pane'),n>=64)
   if(n>=64)assert.equal(await page.textContent('#which'),'Window at width '+fmt(n))
   else assert.match(await page.textContent('#verdict'),/size alone/)
  }
  const invalid=['','-64','2e3','0123','64x','12000001','27','68.5']
  for(const n of invalid){
   await set(n)
   assert.equal(await page.getAttribute('#width','aria-invalid'),'true')
   assert.ok(await page.textContent('#err'))
   assert.equal(await page.textContent('#which'),'Window at width 12,000,000')
  }
  await page.click('#record')
  assert.equal(await page.textContent('#err'),'')
  await page.focus('#left')
  await page.keyboard.press('Space')
  assert.equal(await page.getAttribute('#left','aria-pressed'),'true')
  await page.keyboard.press('Enter')
  assert.equal(await page.getAttribute('#left','aria-pressed'),'false')
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   await page.click('#wall')
   await page.click('#right')
   await page.click('#rule summary')
   await page.click('#local summary')
   const failures=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll('button,.paper,.bounds,.slot,.lanes,#rail,.group,.tip,details')].filter(x=>x.scrollWidth>x.clientWidth+1).map(x=>x.className||x.nodeName))
   assert.deepEqual(failures,[],width+'px')
   await page.click('#rule summary')
   await page.click('#local summary')
   if(width===340)await page.click('#record')
   else if(width!==820)await page.click('#wall')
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
  console.log('PASS matching 8,388,608-bit root, 32 intervals, 64 removals and restores, '+invalid.length+' invalid widths, keyboard, '+widths.length+' screen sizes, offline.')
  const files=[html,__filename,source,path.join(__dirname,'spacing_check.py'),path.join(__dirname,'BandControl.lean')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
