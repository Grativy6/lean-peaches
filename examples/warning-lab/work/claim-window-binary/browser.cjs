'use strict'
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const examples=fs.readFileSync(path.join(__dirname,'jump-rows.txt'),'utf8').trim().split(/\r?\n/).map(row=>row.split(' '))
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true,viewport:{width:1120,height:935}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=sel=>p.locator(sel).textContent()
  const dir=process.argv[3]
  if(dir)await p.screenshot({path:path.join(dir,'opening.png')})
  assert.equal(await text('#value'),'6')
  await p.click('#follow')
  assert.match(await text('#pathHint'),/26/)
  assert(await p.isDisabled('#follow'))
  const n=await p.locator('#path button').count()
  await p.click('#up');assert.equal(await p.locator('#path button').count(),n-1)
  await p.click('#root');assert.equal(await p.locator('#path button').count(),0)
  await p.locator('#tiles button').first().click()
  assert.equal(await p.locator('#path button').count(),1)
  await p.click('#go');assert.equal(await text('#value'),'26')
  await p.click('#go');assert.equal(await text('#value'),'90')
  assert(await p.isDisabled('#go'))
  await p.click('#reset');assert.equal(await text('#value'),'6')
  assert.equal(examples.length,24)
  for(const [k,b,num,first] of examples){
    await p.selectOption('#k',k)
    const got=await p.evaluate(()=>{
       function size(node){
         if(node.answer===null)return 0n
         if(!node.child)return 1n<<BigInt(state.depth-node.j)
         return size(node.child[0])+size(node.child[1])
       }
       return [String(state.b),String(size(state.tree)),String(state.next)]
    })
    assert.deepEqual(got,[b,num,first])
    await p.click('#follow')
    assert((await text('#pathHint')).includes(BigInt(first).toLocaleString('en-US')))
  }
  console.log('PASS jumps, full survivor counts and followed branches at every allowance from 1 through 24')
  await p.selectOption('#k','3');await p.click('#go')
  assert.equal(await text('#value'),'23');assert(await p.isDisabled('#go'))
  await p.selectOption('#k','16');await p.click('#go')
  assert.equal(await text('#value'),'2,881,672,198');assert(await p.isDisabled('#go'))
  const rows=require('./observations.json')
  for(const row of rows){
    const shown=await p.evaluate(k=>{
      const v=document.querySelector('#sweep')
      v.value=String(k);v.dispatchEvent(new Event('input'))
      return ['#hits','#scope','#bound'].map(id=>document.querySelector(id).textContent)
    },row.k)
    assert.equal(shown[0],'Extra bit at '+[String(2*row.k+1),...row.later].join(' and ')+' runs')
    assert.equal(shown[1],row.k<=41?'Lean theorem':'Executable comparison')
    assert(shown[2].endsWith(BigInt(row.bound).toLocaleString('en-US')))
  }
  await p.click('#presets button:first-child')
  assert.match(await text('#hits'),/7 and 23/)
  await p.click('[href="#why"]')
  assert(await p.locator('#why p').first().isVisible())
  console.log('PASS all 128 stored rows and proof scope labels')
  await p.selectOption('#k','24');await p.click('#go')
  await p.click('#presets button:last-child')
  for(const width of [1120,905,830,540,390,320]){
    await p.setViewportSize({width,height:850})
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    if(dir&&width===390){
      await p.locator('#odd').evaluate(el=>el.scrollIntoView())
      await p.screenshot({path:path.join(dir,'phone.png')})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS six widths and no external requests or errors')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
