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
 const tap=async sel=>p.locator(sel).click({timeout:4000})
 const resize=async(width,height=873)=>{await p.setViewportSize({width,height});await fit()}
 assert.equal(await text('#depth'),'3')
 assert.equal(await p.locator('#routes button').count(),38)
 for(const sel of ['#peek','#second'])await tap(sel)
 assert.equal(await text('#wanted'),'13');assert.equal(await text('#actual'),'7')
 assert.equal(await p.locator('#routes .stay').count(),2)
 assert.equal(await p.locator('#routes .lost').count(),36)
 await tap('#routes .lost >> nth=0');assert.match(await text('#why'),/19 ways/)
 await tap('#routes .stay >> nth=1');assert.match(await text('#why'),/All 19 possible/)
 await tap('#follow');assert.equal(await text('#depth'),'4')
 await tap('#prev');await shot('two')
 await tap('[data-depth="243"]');assert.match(await text('#zoom'),/larger/)
 await tap('[data-depth="342"]');assert.ok(await p.locator('#next').isDisabled())
 await resize(390);await shot('narrow');await resize(320);await resize(768);await resize(1140)
 const counts=await p.evaluate(()=>{
   const tested=[]
   for(let d=3;d<=342;d++){
     level=d
     let nKeep=0,nEnd=0
     const q=prime**BigInt(d)
     for(let i=0;i<2;i++){
        const mod=historyRows[i][d-3]
        if(mod<0n||mod>=q/19n||mod%361n!==[214n,290n][i])throw Error('not a proper ending')
        for(let j=0;j<19;j++){
           const n=rowAt(i,j),delta=ways(n)-target
           if(delta%q!==0n)throw Error('current match failed')
           const lift=delta%(q*prime)===0n
           if(lift!==(D.paths[i][d-3]===j))throw Error('bad continuation')
           if(lift&&d<342&&n!==historyRows[i][d-2])throw Error('changed history')
           if(lift)nKeep++;else nEnd++
        }
     }
     if(nKeep!==2||nEnd!==36)throw Error('count')
     tested.push(nKeep+nEnd)
   }
   return tested.reduce((a,b)=>a+b,0)
 })
 assert.equal(counts,12920)
 console.log('PASS 12,920 row endings at depths 3 through 342, all continuation digits and both first readings.')
 await tap('[data-page="branch"]')
 await tap('[data-digit="3"]');assert.match(await text('#activeB'),/1,031/)
 assert.match(await text('#result'),/every precision/)
 await tap('#deeper');assert.equal(await text('#blocked'),'18')
 await tap('#before');await tap('[data-step="17"]');await shot('branch')
 await tap('[data-step="41"]');await fit();await resize(390);await fit();await resize(320);await fit()
 assert.ok(await p.locator('#deeper').isDisabled())
 assert.notEqual(await p.locator('#exponent').evaluate(x=>getComputedStyle(x).color),'rgb(255, 253, 244)')
 const q=await p.evaluate(()=>{
   for(let i=0;i<42;i++){
      stage(i)
      if($('children').querySelectorAll('.open').length!==1||$('children').querySelectorAll('.lost').length!==(i%2?18:9))throw Error('branch count')
      for(const j of digits){
        const v=inspect(base[i]+period[i]*BigInt(j),i+1)[0]
        const el=$('children').children[j]
        if(!el.classList.contains(v===null?'open':v===0?'stay':'lost'))throw Error('digit')
      }
   }
   let total=0
   for(let b=0n;b<500000n;b++){const r=inspect(b)[0];if(r===null)throw Error('unresolved');if(r)total++}
   return [base.at(-1).toString(),total,D.failed]
 })
 assert.equal(q[1],q[2]);assert.equal(q[1],54860)
 await p.fill('#exponent',q[0]);await tap('#testB button');assert.equal(await text('#tested'),'Open at 44')
 await tap('[data-p="45833"]');assert.equal(await text('#tested'),'Depth 6')
 await tap('[data-p="1031"]');assert.equal(await text('#tested'),'All depths')
 await tap('[data-p="17"]');assert.equal(await text('#tested'),'Depth 1')
 console.log('PASS 798 displayed branches. 500,000 exponent checks. Presets and strip boundary verified.')
 await resize(1140);await tap('[data-page="windows"]')
 assert.equal(await text('#reject'),'37')
 await tap('#from6');assert.equal(await text('#reject'),'38')
 await tap('#rare');assert.equal(await text('#reject'),'712')
 await tap('#left');assert.equal(await text('#reject'),'713')
 await tap('#right');await shot('window')
 assert.equal(await p.locator('#matrix .pick').count(),1)
 await tap('#examine');assert.equal(await text('#tested'),'All depths')
 await tap('[data-page="windows"]')
 await p.selectOption('#length','123462')
 await p.fill('#start','500000')
 await resize(390);await resize(320);await resize(1140)
 await tap('#reset')
 const sweep=await p.evaluate(()=>{
  let c=0
  for(const n of [18,342,6498,123462]){
   for(const x of [0,5,6,23,1055,1800,57209,286259,286260,420001,500000]){
    windowAt(x,n)
    let t=0
    for(let i=0;i<n;i++)if(inspect(BigInt(x+i))[0])t++
    if(t!==Number($('reject').textContent.replaceAll(',','')))throw Error('sliding count')
    c++
   }
  }
  return c
 })
 assert.equal(sweep,44)
 console.log('PASS 44 sliding windows checked directly, jumps at 6 and 286260, 320/390/768/1140 widths. No network.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
