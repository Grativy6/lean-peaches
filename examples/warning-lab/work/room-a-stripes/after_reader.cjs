'use strict'
// The page derives the entire odd side. Compare with separately
// evaluated exact readings and the integer polynomial at each child.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'after.html')
const source=path.join(dir,'after-check.json')
const report=JSON.parse(fs.readFileSync(source,'utf8'),(_,v,c)=>typeof v==='number'&&!Number.isSafeInteger(v)?BigInt(c.source):v)
const fmt=x=>x.toLocaleString('en-US')
const widths=[320,340,360,390,414,540,541,720,790,791,850,1152]
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:810}})
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const groups=await page.evaluate(()=>{
   const el=id=>document.getElementById(id)
   const out=[]
   for(const option of el('choose').options){
    el('choose').value=option.value
    el('choose').dispatchEvent(new Event('change'))
    const pairs=[]
    for(const button of el('choices').children){
     button.click()
     if(button.getAttribute('aria-pressed')!=='true')throw Error('selection')
     const actual=Array.from(el('sides').children,card=>[
      card.dataset.k,Array.from(card.querySelectorAll('.tile strong'),v=>+v.textContent),
      Array.from(card.querySelector('.math').textContent.match(/\d+/g),Number).slice(1),
      card.querySelector('.chip').textContent])
     pairs.push([actual,button.querySelector('.status').textContent,
      Array.from(el('full').children,node=>node.lastChild.textContent.trim())])
    }
    out.push([+option.value,el('tally').textContent,pairs])
   }
   return out
  })
  assert.equal(groups.length,16)
  let n=0,broken=0
  for(const [a,title,rows] of groups){
   const ref=report.records.find(x=>x.address===a)
   assert.equal(title,ref.failures.length+' of 4 pairs disagree')
   assert.equal(rows.length,4)
   for(let j=0;j<4;j++){
    const [pair,label,data]=rows[j]
    const expected=ref.pairs[j]
    assert.equal(label,ref.failures.includes(j)?'Different loss':'Same loss')
    if(ref.failures.includes(j))broken++
    for(let i=0;i<2;++i){
     const [k,v,indices,cost]=expected[i]
     const chip=cost?'Pair lost':indices[0]===2?'Split evenly':indices[0]===3?'Keep left':'Keep right'
     assert.deepEqual(pair[i],[String(k),v,indices,chip])
    }
    const x=BigInt(expected[0][0]),y=BigInt(expected[1][0]),m=1n<<BigInt(ref.depth+2)
    assert.deepEqual(data,[x,y,x+y,ref.child,m].map(fmt))
    n++
   }
  }
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   const issues=await page.evaluate(()=>{
    const by=id=>document.getElementById(id)
    const leaks=[]
    for(const btn of by('presets').children){btn.click();if(btn.getAttribute('aria-pressed')!=='true')throw Error('preset')}
    for(const opt of by('choose').options){
     by('choose').value=opt.value;by('choose').dispatchEvent(new Event('change'))
     for(const el of document.querySelectorAll('details'))el.open=true
     for(const b of by('choices').children){
      b.click()
      for(const el of document.querySelectorAll('body,main,button,#context,#sides,article,.tile,#result,#sum,details,footer')){
       if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)leaks.push([opt.value,el.id||el.tagName,el.scrollWidth-el.clientWidth])
      }
     }
    }
    for(const el of document.querySelectorAll('details'))el.open=false
    return leaks
   })
   assert.deepEqual(issues,[],width+'px '+JSON.stringify(issues.slice(0,3)))
   if(process.argv[2]&&[390,850,1152].includes(width)){
    await page.selectOption('#choose',width===850?'58':'10')
    const shot=await page.screenshot({fullPage:true})
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+n+' mirrored pairs, '+broken+' disagreements, '+n*2+' child outcomes, '+widths.length+' widths, all presets, offline.')
  const files=[html,__filename,source,path.join(__dirname,'after_check.py')]
  if(process.argv[2])for(const n of ['390.png','850.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),createHash('sha256').update(fs.readFileSync(f)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
