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

  const data=JSON.parse(require('node:fs').readFileSync(path.join(__dirname,'cells.json'),'utf8'))
  const val=id=>text('#'+id),click=id=>p.click('#'+id)
  const tab=async i=>{
    await click('s'+i)
    await p.waitForSelector(['#one','#lampPage','#proofs'][i])
    await fit()
  }
  assert.equal(await val('old'),'0001');assert.equal(await val('new'),'0001')
  await shot('bit')
  await click('div')
  assert.equal(await val('old'),'Yes');assert.equal(await val('new'),'No')
  await click('odd')
  assert.equal(await val('old'),'33');assert.equal(await val('new'),'1')
  for(const [base,pop] of [[23,375],[29,369],[37,415],[41,372]]){
    await p.click('[data-p="'+base+'"]')
    await click('reveal')
    assert.ok((await val('reason')).includes(String(pop)),String(pop))
    const n=BigInt((await val('nLabel')).replaceAll(',',''))
    assert.equal(n%(205920n*BigInt(base)),1n)
    assert.equal((n-33n)%(2n**37n),2n**36n)
    let term=1n,total=1n
    for(let j=1n;j<=16n;j++){
      term=term*(n+2n-j)/j
      if(j%2n===0n)total+=term
    }
    assert.equal(BigInt((await val('amount')).replaceAll(',','')),total)
    assert.equal(total.toString(2).split('1').length-1,pop)
    await fit()
  }
  await tab(1)
  await shot('lamps')
  await click('loss');assert.ok(!(await val('nWord')).startsWith('15 '))
  await click('best');assert.equal(await val('nWord'),'15 distinct words')
  await p.click('[data-private="0"]');assert.equal(await val('shadows'),'Compatible endings · 0111')
  await p.click('[data-private="1"]');assert.equal(await val('shadows'),'Compatible endings · 1111')
  await p.click('[data-private="-1"]')
  await p.evaluate(data=>{
    const key=document.querySelector('#r'),response=document.querySelector('#shadows')
    const witness=Array.from({length:6435},()=>[])
    data.lists.forEach((l,s)=>l.forEach(r=>witness[r].push(s.toString(2).padStart(4,'0'))))
    for(let i=0;i<6435;i++){
      key.value=i;key.dispatchEvent(new Event('input'))
      const exp=witness[i].length?'Compatible endings · '+witness[i].join(' and '):'No ending passes these readings.'
      if(response.textContent!==exp)throw Error('remainder '+i)
    }
    const buttons=[...document.querySelectorAll('#matrix button:not(.ending)')]
    const saved=[]
    for(let m=0;m<1024;m++){
       buttons.forEach((b,i)=>{if((b.getAttribute('aria-pressed')==='true')!==!!(m&(512>>i)))b.click()})
       const words=new Set(data.words.map(w=>m&w)).size
       if(!document.querySelector('#nWord').textContent.startsWith(words+' '))throw Error('mask '+m)
       if(words===15&&m.toString(2).split('1').length===6)saved.push(m)
    }
    if(saved.join(',')!==data.best.join(','))throw Error('five')
    const ends=[...document.querySelectorAll('#matrix button.ending')]
    ends.forEach((b,i)=>{
      b.click()
      if(document.querySelector('#shown').textContent!==data.words[i].toString(2).padStart(10,'0'))throw Error('word '+i)
    })
  },data)
  await p.click('[data-r="7"]')
  await tab(2);await shot('missing')
  await p.evaluate(data=>{
    const slider=document.querySelector('#m')
    for(const [i,item] of data.plans.entries()){
      document.querySelector('[data-i="'+i+'"]').click()
      for(const step of [0,1,150]){
        slider.value=step;slider.dispatchEvent(new Event('input'))
        const a=document.querySelector('#graph [aria-pressed="true"]')
        if(+(a.dataset.target)!==item.z || a.querySelector('b').textContent!=='0')throw Error('certificate '+i)
        if(!document.querySelector('#proofstep').textContent.includes(item.used.toLocaleString('en-US')))throw Error('image '+i)
      }
      const alt=[...document.querySelectorAll('#graph button')].find(b=>b.querySelector('b').textContent!=='0')
      if(alt){
        alt.click()
        if(!document.querySelector('#none').textContent.includes('appears first'))throw Error('neighbor')
      }
    }
  },data)
  for(const width of [895,810,390,320]){
    await p.setViewportSize({width,height:830})
    for (let i=0;i<3;i++){
      await tab(i)
      if(width===390)await shot('phone'+i)
    }
  }
  await p.reload();await p.waitForSelector('#proofs');await fit()
  console.log('PASS 4 imitations, 3 readers, all 6435 remainders, all 1024 masks, 16 words, 20 classes at 3 steps, 5 widths and offline reload')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
