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
  async function shot(name){
    if(dir)await p.screenshot({path:path.join(dir,name+'.png'),fullPage:true})
  }
  const testView=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await testView()
  assert.equal(await text('#headline'),'The readings match forever.')
  assert.equal(await text('#memory'),'3')
  assert.equal(await text('#width'),'2')
  assert.equal(await p.locator('.bell').count(),1)
  assert.equal(await p.locator('.unlike').count(),0)
  await shot('room')
  await p.click('#next')
  assert.equal(await text('#width'),'1')
  assert.equal(await text('#headline'),'The readings come apart.')
  assert.ok(await p.locator('.unlike').count()>0)
  await p.click('#twin')
  assert.equal(await text('#headline'),'The readings match forever.')
  await p.click('#ahead')
  assert.match(await text('#explain'),/Both starts/)
  await p.click('#back')
  await p.click('[data-k="3"]')
  assert.equal(await text('#last'),'23')
  await p.click('[data-n="16"]')
  assert.match(await text('#explain'),/\+7/)
  await p.click('[data-k="14"]')
  assert.equal(await text('#last'),'29')
  await p.click('#next')
  assert.equal(await text('#bv'),'2')
  assert.equal(await text('#period'),'32')
  await p.click('#home')
  await p.click('[data-b="0"]')
  assert.equal(await text('#memory'),'31')
  assert.equal(await text('#width'),'5')
  await p.click('[data-n="0"]')
  assert.equal(await p.locator('#back').isDisabled(),true)
  await p.locator('#bits').press('ArrowRight')
  assert.equal(await text('#bv'),'1')
  const report=await p.evaluate(()=>{
    let rows=0,pairs=0
    for(const allow of [2,3,14]){
      setK(allow)
      const col=Array(allow+1).fill(0n)
      col[0]=1n
      const counts=[]
      for(let n=0;n<=4200;n++){
        const s=col.reduce((a,b)=>a+b)
        if(s!==read(n,k,5).count)throw Error('Pascal')
        counts.push(s);rows++
        for(let j=k;j>0;j--)col[j]+=col[j-1]
      }
      for(let prec=0;prec<=8;prec++){
        setB(prec)
        for(let i=0;i<=ends[k]+1;i++){
          const r=repeat(i)
          for(let t=0;t<32;t++){
            if((counts[i+t]-counts[r+t])%BigInt(2**prec)!==0n)throw Error('late copy')
            if(read(r+t,k,prec).bell)throw Error('late bell')
          }
          pairs++
        }
        const D=period(k,b)
        const zs=[...document.querySelectorAll('[data-n]')].map(el=>+el.dataset.n)
        if(zs.length!==price(k,b).states||zs.some((n,i)=>n!==i*D))throw Error('phase')
        if(zs.at(-1)<=ends[k]||zs.at(-2)>ends[k])throw Error('boundary')
      }
    }
    return {rows,pairs}
  })
  console.log(report)
  await p.setViewportSize({width:390,height:850})
  await p.click('[data-k="2"]')
  await testView()
  await shot('pocket')
  await p.click('#next')
  await p.click('#twin')
  await p.click('[data-k="14"]')
  await p.click('[data-b="8"]')
  await p.click('#home')
  await p.locator('summary').last().click()
  await testView()
  for(const w of [320,360,540,680,700,782,862,888,940,1140]){
    await p.setViewportSize({width:w,height:950})
    await testView()
  }
  assert.deepEqual(errors,[])
  console.log('PASS offline desktop, phone, controls, independent Pascal rows, late repeats')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exit(1)})
