'use strict'
// Compare every selectable split with the recorded data and count from scratch.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'two-trees.html')
const source=path.join(dir,'window-control.json')
const report=JSON.parse(fs.readFileSync(source,'utf8'))
const data=JSON.parse(/^const reads=(.*)$/m.exec(fs.readFileSync(html,'utf8'))[1])
const num=z=>BigInt(z.replaceAll(',',''))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:850}})
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const records=await page.evaluate(()=>{
   const by=s=>document.getElementById(s)
   const set=(id,x)=>{by(id).value=x;by(id).dispatchEvent(new Event('input'))}
   const pick=i=>document.querySelectorAll('nav button')[i].click()
   const records=[]
   function get(d,a){
    if(+by('depthText').value!==d||+by('address').value!==a||by('cards').hidden)throw Error('controls')
    const cards=Array.from(document.querySelectorAll('article'),c=>[
     c.querySelector('h2').textContent,c.querySelector('.badge').textContent,c.querySelector('.measure').textContent,
     c.querySelector('strong').textContent,Array.from(c.querySelectorAll('tbody tr'),r=>Array.from(r.cells,t=>t.textContent).slice(1))])
    records.push([d,a,by('fork').textContent,cards])
   }
   for(let d=0;d<=8;d++){
    set('depth',d)
    for(let a=0;a<2**d;a++){set('address',a);get(d,a)}
    for(const bad of [-1,'',0.5,2**d]){
     set('address',bad)
     if(!by('cards').hidden||by('warning').hidden)throw Error('invalid input')
    }
   }
   pick(1)
   if(!by('address').readOnly)throw Error('address must be fixed')
   for(let d=9;d<=54;d++){set('depth',d);get(d,99)}
   return records
  })
  assert.equal(records.length,557)
  assert.deepEqual([data.common.length,data.tail.length],[1023,184])
  const drops=[[],[]]
  for(const [d,a,fork,cards] of records){
   const A=BigInt(a),step=2n**BigInt(d)
   assert.equal(num(fork.split(' ').at(-1)),A+step)
   assert.equal(cards.length,2)
   for(let i=0;i<2;i++){
    const ref=report.full_checks[i],k=BigInt(ref.k)
    const [input,badge,measure,total,rows]=cards[i]
    assert.equal(num(input),k)
    assert.equal(num(total),BigInt(ref.distinct))
    const [p,l,r]=rows.map(([index,n,deg],j)=>{
     const x=j===2?A+step:A,m=j===0?step:2n*step
     const count=(k+m-x)/m
     const letter=d+(j>0)<=9?data.common[Number(m+x-1n)]:data.tail[4*(d+(j>0)-10)+2*i+(j===2)]
     assert.equal(index,letter)
     assert.equal(num(n),count)
     assert.equal(num(deg),count+BigInt(letter)-1n)
     return num(deg)
    })
    const loss=Number(p-l-r)
    assert.equal(measure,'1 + '+rows[0][0]+' − '+rows[1][0]+' − '+rows[2][0]+' = '+loss)
    assert.equal(badge,loss?'Loss of '+loss:'No loss')
    if(loss)drops[i].push([a,d,loss])
   }
  }
  for(let i=0;i<2;i++)assert.deepEqual(drops[i].sort((a,b)=>a[0]-b[0]),report.full_checks[i].losses)
  const widths=[320,360,375,390,430,580,690,691,780,781,900,1152]
  for(const width of widths){
   await page.setViewportSize({width,height:850})
   const issues=await page.evaluate(()=>{
    const leaks=[]
    for(const idx of [0,1,2,3]){
     const chosen=document.querySelectorAll('nav button')[idx]
     chosen.click()
     if(chosen.getAttribute('aria-pressed')!=='true')throw Error('preset')
     document.querySelector('details').open=true
     for(const node of document.querySelectorAll('body,nav,button,.adjust,article,table,.hint,.measure,details')){
      if(node.scrollWidth>node.clientWidth+1)leaks.push([idx,node.tagName,node.className,node.scrollWidth,node.clientWidth])
     }
    }
    document.querySelector('details').open=false
    return leaks
   })
   assert.deepEqual(issues,[],width+'px '+JSON.stringify(issues.slice(0,4)))
   if(process.argv[2]&&[390,1152].includes(width)){
    if(width===1152)await page.locator('nav button').first().click()
    const shot=await page.screenshot({fullPage:true})
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 511 early splits and 46 along 99 per input, 36 invalid entries, all four presets at 12 widths, offline.')
  const files=[html,source,__filename]
  if(process.argv[2])for(const n of ['390.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const file of files)console.log(path.basename(file),createHash('sha256').update(fs.readFileSync(file)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
