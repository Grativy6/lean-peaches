'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'half.html')
const sources=['half-search.json','half-extra.json','half-verified.json','half-seven.json'].map(n=>path.join(root,n))
const [base,extra,verified,cases]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const record of [base,extra,verified,cases])for(const [p,h] of Object.entries(record.sha256))
  assert.equal(sha(path.resolve(__dirname,'../..',p)),h)
const fmt=x=>x.toLocaleString('en-US')
const widths=[320,340,370,390,391,425,500,580,640,641,720,780,820,960,1152]
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const results=await page.evaluate(()=>{
    const out=[]
    for(const b of document.querySelectorAll('[data-m]')){
      b.click()
      if(b.getAttribute('aria-pressed')!=='true')throw Error('selection')
      const steps=[]
      for(const t of $('digits').children){
        t.click()
        if(t.getAttribute('aria-pressed')!=='true')throw Error('bit step')
        steps.push([$('score').textContent,$('decision').textContent,$('words').textContent,
          document.querySelectorAll('.owed').length,$('back').disabled,$('next').disabled])
      }
      const routes=Array.from($('rows').children,r=>Array.from(r.children,c=>c.textContent))
      out.push({m:+b.dataset.m,u:$('off').textContent,t:$('mult').textContent,a:$('addr').textContent,
        count:$('total').textContent,size:$('size').textContent,scope:$('scope').textContent,routes,steps})
    }
    return out
  })
  assert.equal(results.length,cases.rows.length)
  let count=0,labels=0
  for(const [j,trial] of results.entries()){
    const row=cases.rows[j],m=row.m
    assert.deepEqual([trial.m,trial.u,trial.t,trial.a,trial.count,trial.size],
      [m,row.offset,row.multiplier,row.address,fmt(row.labels),String(row.routes.length)])
    assert.equal(trial.scope.includes('One chosen'),m>511)
    assert.deepEqual(trial.routes,row.routes.map(([b,i,w,h,n,z])=>
      [String(b),String(i),String(w),(h===n?'≥ ':'')+fmt(h)+' / '+fmt(n),z?'Yes':'No']))
    labels+=trial.routes.length
    assert.equal(trial.steps.length,8)
    for(const [e,[score,decision,words,due,back,next]] of trial.steps.entries()){
      const ok=e<row.extra, need=2*m+e
      assert.equal(score,(ok?'At least '+fmt(need):fmt(row.achieved))+' of '+fmt(need))
      assert.equal(words,'Sum through j = '+fmt(4*m+e)+' · '+fmt(need)+' powers of two needed')
      assert.equal(decision,ok?'Still possible at this check':'Rejected · '+(need-row.achieved)+' short')
      assert.equal(due,ok?0:need-row.achieved)
      assert.equal(back,e===0);assert.equal(next,e===7)
      count++
    }
  }
  const ladder=await page.locator('#ladder strong').allTextContents()
  assert.deepEqual(ladder.map(Number),verified.stillPossibleAfterE)
  assert.equal(verified.whole,base.addresses.length)
  for(const [e,n] of ladder.entries())assert.equal(+n,extra.cases.filter(r=>r[5]>e).length)
  await page.click('#back');assert.equal(await page.textContent('#decision'),'Still possible at this check')
  await page.click('#next');assert.equal(await page.textContent('#decision'),'Rejected · 1 short')
  for(const width of widths){
    await page.setViewportSize({width,height:810})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const m of [41,79,316,1045])for(const e of [0,5,7]){
        show(m,e)
        for(const el of document.querySelectorAll('body,main,section,details,code,table,button,.line,.group,#digits,#status,#counts div,#ladder,footer')){
          if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([m,e,el.tagName,el.id,el.className])
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,3)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        show(w===1152?316:1045,w===820?6:w===340?7:5)
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+labels+' candidate routes, '+count+' readings, six counts, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,...sources,...['half_search.py','half_extra.py','half_verify.py','half_seven.py','band_verify.py'].map(f=>path.join(__dirname,f))]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
