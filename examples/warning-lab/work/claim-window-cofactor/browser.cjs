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
  const fit=async()=>assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth),false)
  await fit()

  const val=id=>text('#'+id)
  const click=id=>p.click('#'+id)
  const open=async i=>{
    await click('t'+i);await p.waitForSelector(['#questions','#descent','#gap','#checks','#seventeen'][i]);await fit()
  }
  const next=()=>p.waitForFunction(()=>!document.querySelector('#run').disabled)
  assert.equal(await val('unique'),'4 of 4 distinct')
  await shot('questions')
  await click('fixed')
  await p.evaluate(()=>{
    const get=id=>document.getElementById(id)
    function fire(id,j){get(id).value=j;get(id).dispatchEvent(new Event('input'))}
    for(let i=1;i<=11;i++)for(let j=1;j<=11;j++){
      fire('left',i);fire('right',j)
      const full=get('unique').textContent.startsWith('4 of')
      if(full!==(Math.min(i,j)===1&&Math.max(i,j)===11))throw Error('Pair '+i+','+j)
    }
    get('plus').click()
    for(let j=1;j<=37;j++){
      fire('third',j)
      if(get('unique').textContent.startsWith('5 of')!==(j===37))throw Error('third '+j)
    }
  })
  await click('fixed');await click('win');assert.equal(await val('unique'),'4 of 4 distinct')
  await shot('fixed')
  await click('miss');assert.notEqual(await val('unique'),'4 of 4 distinct')
  await click('plus');await click('far');assert.equal(await val('unique'),'5 of 5 distinct')
  await open(1);assert.match(await val('answer'),/Row 7 has/)
  for(let id of [0,1,2,3,4]){
    await p.click('[data-case="'+id+'"]')
    if(id===2){assert.match(await val('direct'),/497 and 529/);assert.match(await val('answer'),/passes modulo 3/);await shot('descent')}
    if(id===3)assert.match(await val('answer'),/No match/)
    await fit()
  }
  await open(2);await shot('gap')
  await p.evaluate(()=>{
    const get=id=>document.getElementById(id)
    for(let i=1;i<=32;i++){
      get('range').children[i-1].click()
      const c=get('branches').children.length
      if(c!==(i===32?1:i>16?0:i%2===1||i%8===0?1:2))throw Error('ending '+i)
      if(get('smallCount').textContent!==(2**i).toLocaleString('en-US'))throw Error('power '+i)
    }
  })
  await open(3)
  await p.evaluate(()=>{document.querySelector('#run').click();document.querySelector('#stop').click()})
  assert.match(await val('out'),/Stopped/)
  await click('run');await next();assert.match(await val('out'),/6,467,249 rows/)
  await shot('checks')
  const totals=[]
  for(const id of ['dbl','tpl']){
    await click(id)
    const choices=await p.locator('#classes button').count()
    for(let i=0;i<choices;i++){
      await p.locator('#classes button').nth(i).click()
      await p.evaluate(()=>{
        const m=document.querySelector('#m')
        for(let n of [0,1,33,150]){m.value=n;m.dispatchEvent(new Event('input'))}
      })
      await click('run');await next()
      assert.match(await val('out'),/seven counts match/)
      totals.push(await val('out'))
    }
  }
  assert.equal(totals.length,28)
  await click('dbl')
  await open(4)
  await shot('seventeen')
  await p.evaluate(()=>{
    const get=id=>document.getElementById(id)
    const divs=[68,204,612,1836,3672,14688]
    for(let m=1;m<=864;m++){
      get('times').value=m;get('times').dispatchEvent(new Event('input'))
      const first=divs.findIndex(q=>17*m%q!==0)
      if(first!==[...get('steps').children].findIndex(b=>b.getAttribute('aria-pressed')==='true'))throw Error('stage '+m)
      if(first===-1&&!get('firstFail').textContent.includes('All six'))throw Error('survivor')
      if(first>=0&&!get('firstFail').textContent.includes('Step '+(first+1)))throw Error('label')
    }
    for(let [ix,b] of [...get('steps').children].entries()){
      b.click()
      if(b.getAttribute('aria-pressed')!=='true')throw Error('button '+ix)
    }
  })
  await p.click('[data-r="864"]')
  assert.match(await val('firstFail'),/All six/)
  assert.match(await val('firstFail'),/separate size bound/)
  await click('beyond')
  assert.match(await val('firstFail'),/clears the size test/)
  await p.fill('#times','0');assert.match(await val('firstFail'),/whole number/)
  await p.click('[data-r="1"]')
  for(let width of [900,768,390,320]){
    await p.setViewportSize({width,height:836})
    for(let i=0;i<5;i++){
      await open(i)
      if(i===0){for(const x of ['adapt','plus','fixed']){await click(x);await fit()};await click('win');await fit()}
      if(i===1){await p.click('[data-case="2"]');await fit()}
      if(i===2){await p.click('[data-a="32"]');await fit()}
      if(width===390)await shot('phone'+i)
    }
  }
  await p.reload();await p.waitForSelector('#seventeen');await fit()
  console.log('PASS 121 ordered pairs, 37 final bits, 5 descent examples, 32 multipliers, 28 full periods, 4 step settings per class, 864 multiples of 17, stop, restart, reload and 5 widths')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
