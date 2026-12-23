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

  const data=JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,'cells.json'),'utf8'))
  const read=k=>text('#'+k), click=k=>p.click('#'+k)
  const count=s=>p.locator(s).count()
  const num=s=>Number(s.replaceAll(',',''))
  const open=async(i)=>{
    await click('s'+i);await p.waitForSelector(['#primes','#price','#clocks'][i]);await fit()
  }
  await shot('seats')
  for(let [m,s] of [['all',16],['prime',1],['powers',2]]){
    await click(m);assert.equal(await read('seatsLeft'),'At most '+s)
    assert.equal(await count('.pad.active,.pad.idle'),s)
  }
  await click('prime')
  for(let c of data.left){
    await p.click('[data-c="'+c+'"]')
    assert.equal(await read('status'),c===1?'Stays open':'Ruled out')
    assert.equal(await read('selected'),c+' and '+(c+1))
    const f=data.screens.find(t=>t.c===c)
    const a=(await p.locator('#track span').allTextContents()).map(Number)
    assert.deepEqual(a,f?f.values:[])
    if(f)assert.ok(!a.includes(f.target))
  }
  await p.click('[data-c="55"]')
  await open(1)
  await shot('price')
  await p.evaluate(prices=>{
   const $=id=>document.getElementById(id)
   const fire=el=>{el.click()}
   for(let [d,f,z] of prices) {
     fire(document.querySelector('[data-d="'+d+'"]'))
     if(+$('nrow').value!==f||Number($('bill').textContent.replaceAll(',',''))!==d)throw Error('first '+d)
     fire($('other'))
     if(+$('nrow').value!==z||Number($('bill').textContent.replaceAll(',',''))!==d)throw Error('constructed '+d)
   }
  },data.prices)
  for(const [n,d] of [[33,2],[1679,336],[3359,1680],[10919,840]]){
    await p.click('[data-n="'+n+'"]')
    assert.equal(num(await read('bill')),d)
    assert.equal(await read('bit'),n===33?'Warning adds a bit':'Warning fits')
  }
  await p.fill('#nrow','-5');assert.ok(await p.locator('#invalid').isVisible())
  await p.fill('#nrow','0');assert.equal(await read('bit'),'No overflow')
  await p.fill('#nrow','1000000000');await p.click('#price details summary');await fit()
  await open(2)
  await shot('clocks')
  assert.equal(await read('a3'),'2');assert.equal(await read('a11'),'9')
  await p.click('[data-v="5"]')
  assert.equal(await count('#dial .joint'),1)
  await p.click('#dial button:nth-child(2)')
  assert.match(await read('trial'),/ending 0/)
  await p.evaluate(()=>{
    const $=id=>document.getElementById(id)
    for(let k=11;k<=25;k+=2){
      $('k').value=k;$('k').dispatchEvent(new Event('change'))
      for(let t=1;t<=99;t++){
        $('t').value=t;$('t').dispatchEvent(new Event('input'))
        if(+$('a3').textContent!==20*t%3||+$('a11').textContent!==20*t%11)throw Error('joint')
        const good=Array.from({length:10},(_,i)=>i).filter(i=>2**i%33===20*t%33)
        if(document.querySelectorAll('#dial .joint').length!==good.length)throw Error('coverage')
        if(good.length&&!$('joint').textContent.includes('ends in '+good[0]+'.'))throw Error('period')
      }
    }
    for(let e of $('choices').children){
       e.click()
       if(Number($('t').value)%33!==Number(e.dataset.m))throw Error('picker')
    }
  })
  await p.selectOption('#k','17')
  await p.click('[data-v="1"]')
  for(let width of [810,820,390,320]){
    await p.setViewportSize({width,height:810})
    for(let id of [0,1,2]){
      await open(id)
      if(width===390)await shot('phone'+id)
    }
  }
  await p.reload();await p.waitForSelector('#clocks');await fit()
  console.log('PASS 16 neighboring pairs, 3 modes, 40 prices twice, 792 clock cases, all 33 residue buttons, 5 widths, offline and deep link')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
