'use strict'
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'trails.html')
const read=name=>fs.readFileSync(path.join(dir,name),'utf8')
const rows=name=>read(name).trim().split(/\r?\n/).map(r=>r.split(/\s+/).map(Number))
const count=rows('counts.txt')
const lost=new Map(rows('losses.txt').map(([k,a,d,value])=>[k,[a,d,value]]))
const routes=new Map(JSON.parse(read('run-paths.json')).records.map(([k,a,u,path])=>[k,[a,u,path]]))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:850}})
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const all=await page.evaluate(()=>{
   const by=id=>document.getElementById(id)
   const set=x=>{by('number').value=x;by('number').dispatchEvent(new Event('input'))}
   const raw=x=>Number(x.replaceAll(',',''))
   const rows=[]
   for(const x of [0,1,-1,3.5,2049,'']){
    set(x)
    if(!by('result').hidden||by('invalid').hidden)throw Error('invalid input')
   }
   for(let k=2;k<=2048;++k){
    set(k)
    if(by('result').hidden||!by('invalid').hidden)throw Error('range')
    const parts=Array.from(document.querySelectorAll('#trail li'),node=>{
     const p=node.querySelector('strong').textContent.split(' · depth ')
     const q=node.querySelector('b').textContent.match(/\d+/g)
     return p.map(raw).concat(q.map(raw))
    })
    rows.push([raw(by('title').textContent.slice(10)),raw(by('total').querySelector('strong').textContent),
               by('guess').textContent,parts])
   }
   return rows
  })
  assert.equal(all.length,2047)
  assert.equal(count.length,all.length)
  let visits=0,miss=0
  for(const [k,result,guess,chain] of all){
   assert.deepEqual([k,result],count[k-2].slice(0,2))
   const call=[14,27].includes(k%32)
   const label=call===(result!==k)?'Guess matched':call?'False alarm':'Missed loss'
   assert.equal(guess,label)
   if(label!=='Guess matched')miss++
   const route=routes.get(k)
   let expected=[]
   if(route){
    const [a,u,steps]=route
    expected=[[a,a===10?7:12,2,0,3],...steps.map(([x,d,[l,r]])=>[x,d,3,l[2]+1,r[2]+1])]
    assert.equal(k-result,u)
    visits+=steps.length
   }else if(lost.has(k)){
    const [a,d]=lost.get(k);expected=[[a,d,2,0,1]]
   }
   assert.deepEqual(chain,expected)
   const actual=chain.map(([a,d,p,l,r])=>[a,d,1+p-l-r]).filter(r=>r[2])
   assert.deepEqual(actual,lost.has(k)?[lost.get(k)]:[])
  }
  assert.equal(miss,9)
  assert.equal(visits,53)
  const widths=[320,360,390,420,430,550,710,711,800,850,851,1000,1152]
  for(const width of widths){
   await page.setViewportSize({width,height:810})
   const issues=await page.evaluate(()=>{
    const leaks=[]
    const presets=document.querySelectorAll('button')
    if(presets.length!==13)throw Error('presets')
    for(const button of presets){
     button.click()
     if(button.getAttribute('aria-pressed')!=='true'||document.querySelector('input').value!==button.dataset.k)throw Error('control')
     for(const section of document.querySelectorAll('details'))section.open=true
     for(const el of document.querySelectorAll('body,main,.layout,.counts,aside,.buttons,article,#trail,li,.what,details,footer')){
      if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)leaks.push([el.tagName,el.className,button.dataset.k])
     }
    }
    for(const section of document.querySelectorAll('details'))section.open=false
    return leaks
   })
   assert.deepEqual(issues,[],width+'px '+JSON.stringify(issues.slice(0,5)))
   if(process.argv[2]&&[390,1152].includes(width)){
    await page.locator('button[data-k="'+(width===390?78:2036)+'"]').click()
    const shot=await page.screenshot({fullPage:true})
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 2047 counts, 127 losses with locations, 33 transfers and 53 continuation splits, 9 disagreements, 6 invalid inputs, 13 presets at 13 widths, offline.')
  const files=[html,__filename,...['counts.txt','losses.txt','run-paths.json'].map(n=>path.join(dir,n))]
  if(process.argv[2])for(const n of ['390.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),createHash('sha256').update(fs.readFileSync(f)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
