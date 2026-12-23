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
  const check=async()=>{
    assert.equal(await text('#classes'),'6');assert.equal(await text('#states'),'167')
    assert.equal(await text('#classCost'),'3 bits');assert.equal(await text('#stateCost'),'8 bits')
    assert.match(await text('#picktext'),/15 .*adds a bit/)
  }
  await check()
  if(dir)await p.screenshot({path:path.join(dir,'desktop.png')})
  await p.click('#next');assert.match(await text('#picktext'),/31 .*fits/)
  await p.locator('[data-i="1"]').click();assert.match(await text('#picktext'),/23 .*fits/)
  await p.locator('[data-i="5"]').click();assert.equal(await p.isDisabled('#rank'),true)
  await p.click('#odd');assert.equal(await text('#states'),'1');assert.equal(await text('#stateCost'),'0 bits')
  await p.click('#power');assert.equal(await text('#classes'),'16');assert.equal(await text('#stateCost'),'4 bits')
  await p.click('#zero');assert.equal(await text('#classes'),'16');assert.equal(await text('#states'),'16')
  await p.locator('#b').press('ArrowLeft');assert.equal(await text('#out'),'8')
  await p.fill('#y','170');await p.press('#y','Enter');await p.locator('#y').blur()
  assert.equal(await p.inputValue('#y'),'170');assert.equal(await text('#classes'),'16')
  const result=await p.evaluate(()=>{
    let terms=0,cases=0,classes=0
    for(let k=1;k<=32;k++){
     for(let b=1;b<=10;b++){
      const t=periodTable(k,b), tall=2**(k.toString(2).split('0').length-1)
      let freq=new Map()
      for(let n=0;n<t.size;n++){
       if(n<16||n%83===0||n+1===t.size){
        let v=Number(fullCount(k,n)%BigInt(2**b))
        if(t.data[n]!==v)throw Error('Pascal mismatch')
        terms++
       }
       const q=t.data[n];freq.set(q,(freq.get(q)||0)+1)
      }
      if(freq.size!==2**b)throw Error('missing output')
      for(let y=0;y<2**b;y++){
       let gs=groups(t,y),weight=gs.reduce((u,v)=>u+v.w,0)
       if(gs.length>k||gs.filter(g=>g.d===t.D).length!==tall||weight!==freq.get(y))throw Error('bound')
       if(y%2===1&&weight!==tall)throw Error('odd price')
       for(let a of gs){
        for(let n=a.r;n<t.size;n+=2**a.d)if(t.data[n]!==y)throw Error('wrong suffix')
        let sibling=a.r ^ 2**(a.d-1),bad=false
        for(let n=sibling;n<t.size;n+=2**a.d)if(t.data[n]!==y){bad=true;break}
        if(!bad)throw Error('redundant digit')
       }
       cases++;classes+=gs.length
      }
     }
    }
    return {terms,cases,classes}
  })
  console.log(result)
  await p.click('#reset');await check();await p.click('a[href="#why"]')
  await p.click('summary');assert(await p.locator('#why p').first().isVisible())
  await p.setViewportSize({width:390,height:844})
  await p.click('summary');await p.evaluate(()=>scrollTo(0,0))
  if(dir)await p.screenshot({path:path.join(dir,'phone.png'),fullPage:true})
  for(const [w,k] of [[390,7],[320,32],[768,17],[940,12],[360,15],[420,1]]){
    await p.setViewportSize({width:w,height:844})
    await p.selectOption('#k',String(k))
    await p.evaluate(()=>{el('b').value=10;el('y').value=1023;refresh()})
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    assert(await p.evaluate(()=>Array.from(document.querySelectorAll('.values span,.leaf')).every(e=>e.scrollWidth<=e.clientWidth+1)))
  }
  assert.deepEqual(errors,[])
  console.log('PASS controls, all displayed limits and precisions, no external requests, narrow and wide layouts')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
