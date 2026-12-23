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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'final-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  const fs=require('node:fs')
  const refs=JSON.parse(fs.readFileSync(path.resolve(__dirname,'words.json'),'utf8'))
  assert.deepEqual(await p.evaluate(()=>words),refs)
  for(const [j,w] of refs.entries()){
    await p.click(j?'#odd':'#even')
    assert.equal(await text('#record'),w.maximum+' ones')
    assert.equal(await p.locator('.core').count(),w.maximum)
    assert.equal(await text('#bits'),w.excerpts[0].bits)
    assert.equal(await text('#windowTitle'),'1 match')
    await shot(j?'odd':'even')
    await p.click('#more')
    assert.equal(await text('#windowTitle'),'0 matches')
    await p.click('#less')
    await p.click('#bits button:nth-child(48)')
    assert.ok(await p.locator('.core').count()<w.maximum)
    await p.click('#restore')
    assert.equal(await text('#bits'),w.excerpts[0].bits)
    await p.click('#inject')
    assert.equal(await p.locator('.core').count(),64)
    assert.match(await text('#wordStatus'),/test triggered/)
    assert.equal(await text('#windowTitle'),'0 matches')
    if(j)await shot('planted')
    await p.click('#bits button:nth-child(80)')
    assert.equal(await p.locator('.core').count(),63)
    assert.ok(!(await text('#wordStatus')).includes('triggered'))
    await p.click('#restore')
    assert.equal(await text('#bits'),w.excerpts[0].bits)
    for(let i=1;i<=64;i++){
      const observed=await p.evaluate(i=>{slider(i);return $('windowTitle').textContent},i)
      const value=w.counts[i-1]||0
      assert.equal(observed,value.toLocaleString('en-US')+(value===1?' match':' matches'))
    }
  }
  console.log("PASS both 96-bit excerpts, restore, positive and negative controls, 128 bar readings")
  await p.click('#turnTab')
  await p.click('#lo')
  assert.equal(await text('#sign'),'Above')
  await p.click('#next')
  assert.equal(await text('#sign'),'Below')
  assert.equal(await text('#row'),'562')
  await shot('cross')
  await p.click('#k23')
  assert.equal(await text('#quadratic'),'0')
  assert.equal(await text('#cubic'),'85,008')
  assert.equal(await text('#sign'),'Above')
  await shot('twenty-three')
  const examined=await p.evaluate(()=>{
    let count=0
    for(let k=3;k<=30;k++){
      const factor=[1n],p=[1n]
      for(let j=0;j<k;j++){
        factor.push(0n);p.push(0n)
        for(let i=j+1;i>=0;i--){
          factor[i]=factor[i]*BigInt(k-3-2*j)+(i?factor[i-1]:0n)
          p[i]=BigInt(2*(j+1))*p[i]+factor[i]
        }
      }
      if(p[k]!==1n||p[k-1]!==0n||p[k-2]!==BigInt(k*(k-1)*(23-k)/6)||p[k-3]!==BigInt(8*k*(k-1)*(k-2)))throw Error('coefficient')
      for(let n=220;n<=1100;n++){
        const o=normalized(k,n),test=p.reduceRight((t,v)=>t*o.x+v,0n)
        if(test!==o.a||!Number.isFinite(o.y)||o.y===0||Math.sign(o.y)!==(o.error>0n?1:-1))throw Error('plot')
        if(k===24&&(o.error>0n)!==(n<=561))throw Error('crossing')
        count++
      }
    }
    return count
  })
  console.log("PASS every plot sample",examined)
  await p.click('#gapTab')
  assert.equal(await text('#levels'),'4,194,301')
  assert.equal(await text('#delta'),'67,108,820')
  await shot('windows')
  for(const u of [33554432,33554433,111000000,1000000000]){
    await p.fill('#width',String(u))
    await p.locator('#width').press('Enter')
    for(const [j,s] of [22,15,8,3].entries()){
      const m=2**(j+1)
      await p.click('#pressure button:nth-child('+(j+1)+')')
      const w=Number((await text('#levels')).replaceAll(',',''))
      assert.equal(m,Number(await text('#cap')))
      assert.ok(16*w<m*(u-s)&&16*(w+1)>=m*(u-s))
    }
  }
  for(const width of [320,375,680,768,980]){
    await p.setViewportSize({width,height:830})
    await p.click('#signalTab');await p.click('#odd');await fit()
    if(width===375)await shot('phone')
    await p.click('#turnTab');await p.click('#hi');await fit()
    await p.click('#gapTab');await fit()
    assert.ok(await p.evaluate(()=>$('width').clientWidth>=130))
  }
  assert.deepEqual(errors,[])
  console.log('PASS 16 window endpoints, six widths and three views with no network access')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
