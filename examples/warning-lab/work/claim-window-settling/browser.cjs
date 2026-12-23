'use strict'
const assert=require('node:assert/strict')
const path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const dir=process.argv[3],p=await browser.newPage({offline:true,viewport:{width:1140,height:955}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=s=>p.locator(s).textContent()
  const snap=async file=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+file+'.png'),fullPage:true})}
  const fs=require('node:fs')
  const observations=fs.readFileSync(path.join(__dirname,'fast.txt'),'utf8').trim().split(/\r?\n/).map(x=>x.split(' '))
  const zero=observations.filter(x=>x[0]==='zero').map(v=>v.slice(1).map(Number))
  const stream=observations.filter(x=>x[0]==='stream').map(v=>v.slice(1).map(Number))
  assert.deepEqual(await p.evaluate(()=>ledger),zero)
  assert.deepEqual(await p.evaluate(()=>{
    const atMirror=i=>{const M=1n<<BigInt(i);return (M+2n-source[i])%M}
    return profile.map(x=>[x.i,Number(x.a),Number(atMirror(x.i)),x.ca,count(x.i,atMirror(x.i)),x.cb])
  }),stream)
  assert.equal(await text('#aVal'),'378')
  assert.equal(await text('#aCount'),'257')
  assert.equal(await text('#bBits'),'9')
  await snap('same')
  await p.click('#next')
  assert.equal(await text('#aVal'),'33,146')
  assert.equal(await text('#bVal'),'378')
  assert.equal(await text('#aCount'),await text('#bCount'))
  assert.equal(await p.locator('#aWord mark').count(),1)
  await p.click('[data-b="18"]')
  assert.equal(await text('#aBits'),'10');assert.equal(await text('#bBits'),'11')
  await snap('price')
  await p.click('#mirror');await p.click('#freeze')
  assert.equal(await text('#aVal'),await text('#bVal'))
  await p.click('[data-b="40"]')
  assert.equal(await text('#aCount'),'1,048,577')
  assert.equal(await text('#aBits'),'21')
  await p.click('#reset');await p.locator('#meter').press('ArrowRight')
  assert.equal(await text('#size'),'16 bits')
  await p.locator('#other summary').click()
  await p.selectOption('#k','63');assert.match(await text('#ledger'),/91,963/)
  await p.locator('#other summary').click()
  const controls=await p.evaluate(()=>{
    let total=0
    for(const mode of [false,true]){
      reflected=mode
      for(let cut=1;cut<=40;cut++){
        integer=at(cut);rebuild()
        for(const r of profile){
          if(r.i<=cut && (r.a!==r.b||r.ca!==r.cb))throw Error('prefix failure')
          if(r.ca!==2**Math.ceil(r.i/2)+1||r.pa!==Math.ceil(r.i/2)+1)throw Error('line failure')
          if(r.cb<1)throw Error('missing reading')
          total++
        }
      }
    }
    reset();return total
  })
  console.log('PASS',controls,'freeze comparisons')
  await p.setViewportSize({width:390,height:885});await p.evaluate(()=>scrollTo(0,0));await snap('phone')
  for(const w of [320,360,390,600,728,930,1120]){
    await p.setViewportSize({width:w,height:880})
    await p.click('[data-b="40"]');await p.click('#freeze')
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    const size=await p.evaluate(()=>Array.from(document.querySelectorAll('.digits,.figs,button,.card,.pair')).filter(e=>e.scrollWidth>e.clientWidth+1).map(e=>[e.id,e.clientWidth,e.scrollWidth]))
    assert.deepEqual(size,[])
    await p.click('#chart',{position:{x:32,y:70}})
    assert(+(await p.inputValue('#meter'))<=2)
    await p.click('#reset')
  }
  assert.deepEqual(errors,[])
  console.log('PASS 64 table entries, 40 signal and mirror rows, controls, 7 widths and offline use')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
