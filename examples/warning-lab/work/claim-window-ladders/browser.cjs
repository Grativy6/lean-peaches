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
  const file=path.join(__dirname,'positions.txt')
  const data=require('node:fs').readFileSync(file,'utf8').trim().split(/\r?\n/).map(l=>l.split(' ').map(Number))
  const pic=async name=>{if(dir)await p.screenshot({path:path.join(dir,'v2-'+name+'.png'),fullPage:true})}
  assert.deepEqual(await p.evaluate(()=>slots),data)
  assert.equal(await text('#who'),'393,230 runs')
  assert.match(await text('#m17'),/reduces to 17.*gives 1/)
  assert.match(await text('#m7'),/reduces to 38.*gives 18/)
  await pic('grid')
  assert.equal(await p.locator('.glyph').count(),360)
  await p.locator('.glyph[aria-pressed="true"]').press('ArrowRight')
  assert.equal(await text('#ix'),'4')
  await p.click('#known')
  assert.equal(await text('#who'),'37 runs')
  assert.equal(await p.locator('.glyph:not(.muted)').count(),4)
  await p.click('#big')
  assert.equal(await p.locator('.glyph:not(.muted)').count(),18)
  assert.equal(await text('#ix'),'19')
  await p.click('#survive')
  assert.equal(await p.locator('.glyph:not(.muted)').count(),1)
  assert.equal(await text('#who'),'393,230 runs')
  const report=await p.evaluate(()=>{
    const bins={}
    slots.forEach(([r,a,j,b,x,u,w],i)=>{
      choose(i,'other')
      const k=groups[i]
      bins[k]=(bins[k]||0)+1
      if(+el('stage').value!==j||+el('origin').value!==Math.floor(i/20))throw Error('selection')
      const num=s=>Number(el(s).textContent.replaceAll(',',''))
      if(num('input')!==4+a+2**(j+1)-2||num('output')!==2*a+2**(j+1)-2)throw Error('digits')
      if(k==='low' && b>5 || k==='peak' && (x!==37||b!==6))throw Error('range')
      if(k==='exception' && (examine(w,127).pass||r!==14||j!==3||x!==393230))throw Error('late survivor')
    })
    reset()
    for(let k=2;k<=64;k++)for(let j=0;j<32;j++){
      if(bound(k,j+1).val-bound(k,j).val!==k*(k-1))throw Error('growth')
    }
    return bins
  })
  console.log(report)
  assert.deepEqual(report,{low:45,peak:4,sea:310,exception:1})
  await p.click('#general')
  assert.equal(await text('#atMost'),'At most 8,676 hits')
  await p.click('#square');assert.equal(await text('#atMost'),'At most 8,982 hits')
  await p.click('#one');assert.equal(await text('#atMost'),'2,097,151 hits')
  await p.click('#start18')
  await pic('ceiling')
  await p.click('#reset')
  await p.setViewportSize({width:390,height:882})
  await p.evaluate(()=>scrollTo(0,0))
  await pic('mobile')
  for(let w of [320,360,390,580,780,996,1120]){
   await p.setViewportSize({width:w,height:880})
   await p.click('#big')
   await p.click('summary:visible')
   for(const id of ['study','general']){
     await p.click('#'+id)
     const z=await p.evaluate(()=>[document.documentElement.scrollWidth,innerWidth,Array.from(document.querySelectorAll('button,.card,.metric')).filter(e=>e.scrollWidth>e.clientWidth+1).map(e=>[e.tagName,e.id])])
     assert(z[0]<=z[1]&&!z[2].length,JSON.stringify(z))
   }
   await p.click('#reset')
  }
  assert.deepEqual(errors,[])
  console.log('PASS grid, 2016 changes in bounds, controls, 7 widths, no external requests')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
