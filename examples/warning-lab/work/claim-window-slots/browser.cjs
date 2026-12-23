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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'checked-'+name+'.png'),fullPage:true})}
  async function fit(){assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)}
  const saved=JSON.parse(require('fs').readFileSync(path.join(__dirname,'seeds.json')))
  assert.deepEqual(await p.evaluate(()=>seeds),saved)
  assert.equal(await text('#candidate'),'33')
  assert.equal(await text('#actual'),'32')
  await shot('slots')
  assert.equal(await text('#exact'),'4294967296')
  await p.click('#back')
  assert.match(await text('#explain'),/supply 1 more/)
  await p.click('#forward')
  await p.click('#forward')
  assert.equal(await text('#candidate'),'68,719,476,769')
  assert.match(await text('#decision'),/odd factor/)
  await p.click('#back')
  await p.click('[data-k="18"]')
  assert.equal(await text('#candidate'),'37')
  await p.click('#move')
  assert.equal(await text('#candidate'),'17,179,869,221')
  await p.click('[data-k="20"]')
  assert.equal(await text('#candidate'),'41')
  await p.click('#move')
  assert.equal(await text('#candidate'),'2,199,023,255,593')
  await p.click('#half')
  await p.click('[data-pick="18"]')
  assert.equal(await text('#candidate'),'3,014,674')
  assert.equal(await text('#actual'),'24')
  assert.match(await text('#explain'),/then 37/)
  assert.equal(BigInt(await text('#exact'))%127n,37n)
  await shot('two-checks')
  await p.click('[data-pick="13"]')
  assert.equal(await text('#candidate'),'131,085')
  assert.equal(await text('#length'),'279 bits')
  assert.match(await text('#explain'),/then 0/)
  await p.click('[data-i="0"]')
  await p.locator('[data-i="0"]').press('ArrowRight')
  assert.match(await text('#branch'),/17 /)
  await p.click('#base')
  assert.equal(await text('#j'),'0')
  await p.locator('#k').fill('128')
  await p.locator('#k').press('Enter')
  assert.match(await text('#other'),/256 hits/)
  const report=await p.evaluate(()=>{
    let positions=0
    // Independent integer Horner evaluation of k! times the sum.
    for(const h of [16,18,20]){
      let P=[1n],F=[1n],fac=1n
      for(let r=1n;r<=h;r++){
        F=[...F,0n].map((v,i)=>(F[i-1]||0n)+(1n-r)*v)
        P=F.map((v,i)=>v+r*(P[i]||0n))
        fac*=r
      }
      for(let r=0;r<h;r++){
        let prev=0n
        for(let t=0;t<=96;t++){
          const a=measure(h,r,t)
          const n=P.reduceRight((tot,z)=>a.n*tot+z,0n)/fac
          if(n!==a.c || a.z<t+a.v || a.n>=pow(a.width))throw Error('invalid lift')
          if(t && a.n%pow(a.width-1)!==prev)throw Error('did not extend')
          if(a.valid!==(a.n===BigInt(2*h+1)))throw Error('wrong classification')
          prev=a.n;positions++
        }
      }
    }
    for(let i=16;i<=4096;i++){
      const [u,v]=limits(i)
      if(u!==33*i*i*(i.toString(2).length+2)||v!==8*((13*i+1)*(i*(i.toString(2).length+1)+2)+2))throw Error('bound')
    }
    return {positions,levels:4096-15}
  })
  assert.equal(report.positions,5238)
  console.log(JSON.stringify(report))
  await p.setViewportSize({width:390,height:870})
  await p.click('[data-k="16"]')
  await shot('pocket')
  await p.click('[data-k="20"]')
  await p.click('[data-i="6"]')
  await p.locator('#slide').press('End')
  assert.equal(await text('#j'),'96')
  await p.locator('summary').first().click()
  await p.locator('summary').last().click()
  for(const w of [320,345,390,500,567,722,748,785,880,930,1000,1140]){
    await p.setViewportSize({width:w,height:1000})
    await fit()
  }
  assert.deepEqual(errors,[])
  console.log('PASS 54 branches, all slider positions, fixed thresholds, controls, widths, offline')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exit(1)})
