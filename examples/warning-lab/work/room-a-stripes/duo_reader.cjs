'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'duo-check.json'),html=path.join(__dirname,'duo.html')
const saved=JSON.parse(fs.readFileSync(source))
for(const [f,h] of Object.entries(saved.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,395,396,440,570,571,650,710,711,820,960,1152]
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  assert.deepEqual(await page.evaluate(()=>[odd,even,classes]),[saved.odd,saved.even,saved.words])
  const totals=await page.evaluate(()=>{
   const out=[]
   for(let t=3;t<=38;t++){
    round(t)
    const get=id=>BigInt($(id).textContent.replaceAll(',',''))
    if(get('newD')+1n!==get('oldD')||get('oldJ')+2n!==get('newJ'))throw Error('independence')
    out.push([get('newD').toString(),get('newJ').toString()])
   }
   return out
  })
  for(let t=3;t<=38;t++){
   const [n,o,e,d,u]=saved.rows[t-1].map(BigInt)
   assert.equal(n,4n**BigInt(t))
   assert.equal(o*4n,n)
   assert.equal(e*12n,n+32n)
   assert.equal(e+8n,4n*(d+u))
   assert.deepEqual(totals[t-3],[d.toString(),(d+u).toString()])
  }
  const summary=await page.evaluate(({checks,late})=>{
   for(const [a,n,answer] of checks){
    present(BigInt(a),BigInt(n))
    if(count(BigInt(a),BigInt(n)).kept!==BigInt(answer))throw Error('interval '+a+' '+n)
    if(answer==='0'?!$('total').textContent.startsWith('No full'):!$('total').textContent.startsWith(fmt(BigInt(answer))+' '))throw Error('display')
   }
   for(const [v,d] of late){
    const s=BigInt(v)
    follow(s)
    if(!($('why').textContent.includes('depth '+d)===Boolean(d)))throw Error('late depth')
    if(evaluate(s).state!==(d?'late':'open'))throw Error('return state')
    for(let i=0;i<64;i++){
     const k=s+(BigInt(i)<<77n)
     if((evaluate(k).state==='late')!==Boolean(d))throw Error('continuation')
    }
   }
   for(let r=0n;r<128n;r++)if((evaluate(r).state!=='direct')!==(r===47n))throw Error('direct')
   let seen=0
   for(const [w,b] of classes){
    for(let i=0n;i<4n;i++){
     const s=BigInt(b)+i*pow(w)
     const q=evaluate(s)
     if(['direct','early'].includes(q.state)||count(s,1n).kept!==BigInt(q.state!=='late'))throw Error('word')
    }
   }
   for(let j=0n;j<16384n;j++){
    const s=47n+j*128n,q=evaluate(s)
    const accepted=!['direct','early','late'].includes(q.state)
    if(accepted!==(count(s,1n).kept===1n))throw Error('single '+j)
    if(accepted)seen++
   }
   for(const s of first)if(evaluate(s).state!=='full')throw Error('known full block')
   return seen
  },{checks:saved.intervals,late:saved.late})
  const fill=async(id,v)=>page.fill('#'+id,String(v))
  const enter=async(id,v)=>{await fill(id,v);await page.press('#'+id,'Enter')}
  await page.click('[data-s="6063"]')
  assert.match(await page.textContent('#title'),/All 44/)
  await page.click('[data-s="559"]')
  assert.match(await page.textContent('#title'),/loses/)
  await page.click('[data-s="518191"]')
  assert.match(await page.textContent('#title'),/Both paths/)
  await page.click('[data-s="5235671380268234110101551"]')
  assert.match(await page.textContent('#title'),/undecided/)
  const bad=['','-1','+1','1.2','04','1e3','1'.repeat(121)]
  for(const v of bad){
   await enter('s',v)
   assert.ok(await page.textContent('#startError'))
   assert.match(await page.textContent('#title'),/undecided/)
  }
  await page.click('#wall')
  await page.click('[data-case="1"]')
  assert.equal(await page.textContent('#taken'),'448')
  assert.match(await page.textContent('#comparison'),/2,736,128/)
  for(const v of [...bad,'0']){
   await enter('n',v)
   assert.ok(await page.textContent('#longError'))
   assert.equal(await page.textContent('#taken'),'448')
  }
  const wide='9'.repeat(119)
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   for(const state of ['record','wall']){
    await page.click('#'+state)
    if(state==='record'){
     await page.evaluate(()=>round(38))
     await enter('s',((10n**118n)+47n).toString())
    }else{
     await fill('a',wide)
     await enter('n',wide)
    }
    const spill=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll('section,.pane,.panel,.trails,table,.number,button,.group,.banner,form')].filter(x=>x.clientWidth&&x.scrollWidth>x.clientWidth+1).map(x=>x.id||x.className||x.nodeName))
    assert.deepEqual(spill,[],width+' '+state)
   }
   if(process.argv[2]&&[340,820,1152].includes(width)){
    if(width===820)await page.click('[data-case="1"]')
    else{
     await page.click('#record')
     await page.click(width===340?'[data-s="6063"]':'[data-s="26589047229808068519983"]')
     await page.evaluate(()=>round(4))
    }
    await page.evaluate(()=>{document.activeElement.blur();scrollTo(0,0)})
    await page.mouse.move(0,0)
    const out=path.join(process.argv[2],width+'.png')
    const shot=await page.screenshot({fullPage:true})
    if(fs.existsSync(out))assert.ok(fs.readFileSync(out).equals(shot),'changed '+out)
    else fs.writeFileSync(out,shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 36 joint counts, 512 return endings, 74 classes, 16384 starts ('+summary+' retained), '+saved.intervals.length+' intervals, 15 invalid entries, '+widths.length+' sizes, offline.')
  const files=[html,__filename,source,path.join(__dirname,'duo_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
