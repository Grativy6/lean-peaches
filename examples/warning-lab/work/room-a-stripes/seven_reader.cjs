'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const sources=['seven-bits.json','seven-replay.json','half-extra.json','half-seven.json'].map(f=>path.join(root,f))
const [masks,rep,early,prior]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const r of [masks,rep,early,prior])for(const [f,h] of Object.entries(r.sha256))
  assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const html=path.join(__dirname,'seven.html'),widths=[320,340,390,391,450,530,600,601,730,790,791,820,960,1152]
const cases=early.cases.filter(r=>r[1]===1&&r[2]===7).map(([m,b,i,w,u,e])=>[m,u,e])
const fmt=x=>x.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const data=await page.evaluate(()=>{
    const early=[]
    for(let m=28;m<=511;m++){
      const rec=inspect(m)
      if(rec.fits&&rec.first!==0)early.push([m,String(rec.u),rec.first])
    }
    return {pattern,early,counts,panels:Array.from(document.querySelectorAll('.numbers strong'),e=>e.textContent)}
  })
  assert.deepEqual(data.early,cases)
  assert.equal(data.pattern,masks.template)
  assert.deepEqual(data.counts,masks.totals)
  assert.deepEqual(data.panels,[0,16,19,20].map(e=>fmt(masks.totals[e])))
  for(const trial of [...prior.rows,rep.fullCase]){
    const actual=await page.evaluate(m=>{
      show(m)
      const rec=inspect(m)
      return [rec.fits,$('offset').textContent,rec.first,$('verdict').textContent]
    },trial.m)
    assert.deepEqual(actual,[true,trial.offset,trial.extra,'First miss at extra bit '+trial.extra])
  }
  await page.fill('#m','4194304');await page.press('#m','Enter')
  assert(await page.isDisabled('#plus'))
  for(const sample of masks.through16){
    const actual=await page.evaluate(m=>{
      show(m)
      const {sign,low,u,first}=inspect(m)
      const grid=Array.from($('word').children)
      return {sign,low,bits:u.toString(2).length,first,observed:$('actual').textContent,
        expected:grid.map(c=>c.children[1].textContent).join(''),
        next:grid.map(c=>c.children[2].textContent).join(''),classes:grid.map(c=>c.className),
        result:$('verdict').textContent,scope:$('scale').textContent}
    },sample.m)
    const e=sample.firstFailure
    assert.deepEqual([actual.sign,actual.low,actual.bits,actual.first,actual.observed],
      [sample.sign,sample.lower16,sample.offsetBits,e,sample.nextBits])
    assert.equal(actual.expected,masks.template);assert.equal(actual.next,sample.nextBits)
    assert.deepEqual(actual.classes,Array.from({length:25},(_,j)=>j<e?'same':j===e?'stop':'plain'))
    assert.equal(actual.result,'First miss at extra bit '+e)
    assert.equal(actual.scope,fmt(masks.totals[e-1])+' widths reached this check. '+fmt(masks.totals[e])+' went further.')
  }
  await page.click('[data-m="28"]')
  assert(await page.isDisabled('#minus'))
  assert.equal(await page.textContent('#verdict'),'Ruled out by size')
  await page.click('#plus');assert.equal(await page.inputValue('#m'),'29')
  await page.click('#minus');assert.equal(await page.inputValue('#m'),'28')
  for(const v of ['','27','4194305','4e2','10.5','-1','1,653']){
    await page.fill('#m',v);await page.press('#m','Enter')
    assert.equal(await page.getAttribute('#m','aria-invalid'),'true')
    assert.equal(await page.textContent('#verdict'),'Ruled out by size')
  }
  await page.click('#wall')
  assert.equal(await page.getAttribute('#m','aria-invalid'),null)
  for(const width of widths){
    await page.setViewportSize({width,height:800})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const m of [28,41,316,1653,3765136]){
        show(m)
        for(const el of document.querySelectorAll('body,main,section,form,.line,.group,article,button,#word,#word div,details,code,footer')){
          if(el.scrollWidth>el.clientWidth+1)out.push([m,el.id,el.tagName,el.className])
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        show(w===340?3765136:w===820?28:1653)
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 484 initial widths, '+cases.length+' surviving sample-seven offsets, five original sums, six long matches, 7 invalid inputs, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,...sources,path.join(__dirname,'seven_bits.py'),path.join(__dirname,'seven_replay.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
