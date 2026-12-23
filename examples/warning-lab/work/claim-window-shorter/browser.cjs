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
  const shot=async name=>{if(dir)await p.screenshot({path:path.join(dir,'meter-'+name+'.png'),fullPage:true})}
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()
  const shown=async id=>Number((await text(id)).replaceAll(',',''))
  assert.equal(await shown('#new'),16982)
  assert.equal(await shown('#old'),102674)
  assert.equal(await shown('#limit'),45)
  assert.deepEqual(await Promise.all(['#raw','#left17','#left19','#left13'].map(shown)),[11329,82,29,0])
  await shot('chart')
  await p.click('#single')
  assert.equal(await shown('#raw'),498)
  await p.click('#jump')
  assert.equal(await shown('#k'),24)
  assert.equal(await shown('#left19'),1)
  await p.focus('#allow')
  await p.keyboard.press('ArrowLeft')
  assert.equal(await shown('#k'),22)
  const cases=await p.evaluate(()=>{
    const events=['input','change']
    let ticks=0,configs=0
    for(let k=16;k<=64;k+=2){
      const a=document.getElementById('allow')
      a.value=k
      a.dispatchEvent(new Event(events[0]))
      const x=data[(k-16)/2],l=Math.floor(Math.log2(k)),P=k*(l+3),D=13*k,K=(D+1)*(2*l+5)+2
      const v=Math.max(2*k*(3*P+4)+2*P+2,8*K,D+2*(Math.floor(7*K/2)+1)+2*D*(Math.floor(Math.log2(D))+3)+3)
      function num(id){return Number(document.getElementById(id).textContent.replaceAll(',',''))}
      if(num("new")!==(48*l+128)*k+6*l+24||num("old")!==v||num("reach")!==32766+l||num("limit")!==(k===46?45:k+1))throw Error("range "+k)
      if(num("left13")||num("left19")!==x.rescue.length||num("raw")!==x.slots-x.counts[0]-x.counts[1]||num("left17")!==x.counts[3]+x.counts[4])throw Error("gate "+k)
      ticks++
    }
    for(let [i,o] of hitCases.entries()){
      const target=document.getElementById('sample')
      target.value=i;target.dispatchEvent(new Event('change'))
      for(let mode=0;mode<2;mode++){
        const n=mode?2*o.k+1:o.n,full=sum(n,o.k)
        if(((full&(full-1n))===0n)!==!!mode)throw Error('truth')
        const bits=full.toString(2)
        if(!mode&&(bits.length!==o.len||bits.length-bits.lastIndexOf('1')-1!==o.v))throw Error('bit count')
        const tests=[...document.querySelectorAll(".gate")]
        for(let j=0;j<8;j++){
          for(let [u,b] of tests.entries()){
            const want=!!(j&(1<<u))
            if((b.getAttribute('aria-pressed')==='true')!==want)b.click()
            let t=+b.dataset.bits,m=2**t-1
            const val=+Number(full%BigInt(m))
            if(want&&(!b.textContent.includes(fmt(val))||!b.textContent.includes(fmt(n%m))||b.classList.contains('bad')!==(!mode&&t===13)))throw Error("test mismatch "+[i,mode,j,u])
          }
          configs++
        }
        document.getElementById('half').click()
      }
    }
    return [ticks,configs]
  })
  assert.deepEqual(cases,[25,464])
  await p.selectOption('#sample','0')
  await p.click('#reset')
  await p.click('[data-bits="17"]')
  await p.click('[data-bits="19"]')
  assert.match(await text('#reading'),/try 13/i)
  await p.click('[data-bits="13"]')
  assert.match(await text('#reading'),/catches/)
  await p.click('[data-mode=all]')
  await p.click('#jump')
  await p.locator('#allow').focus()
  await p.keyboard.press('End')
  await p.keyboard.press('Home')
  await p.click('#next')
  assert.equal(await shown('#k'),18)
  await p.click('#prev')
  assert.equal(await shown('#k'),16)
  assert.match(await text('#prefix'),/^84 digits · match/)
  assert.match(await text('#suffix'),/^42 digits · match/)
  assert.match(await text('#meters'),/4,200 bits.*1, 1, 1/)
  await p.click('#moreLow')
  assert.match(await text('#earned'),/43 from the right/)
  await p.click('#moreTop')
  assert.match(await text('#earned'),/Both new digits/)
  await p.click('#moreLow')
  assert.match(await text('#earned'),/85 from the left/)
  await p.click('#restore')
  assert.match(await text('#earned'),/Every visible/)
  assert.equal(await p.evaluate(()=>B.length===4200&&A.length===4200&&B.slice(0,84)===A.slice(0,84)&&A.slice(-42)===B.slice(-42)&&B[84]==='1'&&B.at(-43)==='1'),true)
  if(dir)await p.locator('#edge').screenshot({path:path.join(dir,'meter-panel.png')})
  for(const w of [320,360,412,790,1200]){
    await p.setViewportSize({width:w,height:900})
    await p.evaluate(()=>{select(46);document.querySelectorAll('details').forEach(e=>e.open=true)})
    await fit()
    if(w===360)await shot('phone')
    if(w===1200)await shot('all')
  }
  assert.deepEqual(errors,[])
  console.log('PASS 25 cutoffs, all 29 candidates with eight test subsets at the reported row and halfway, 464 configurations, five widths, keyboard, reset, four high/low masks, no network')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
