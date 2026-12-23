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
  const clickTab=name=>p.locator('[data-tab="'+name+'"]').click()
  assert.deepEqual(errors,[])
  assert.match(await text('#lesson'),/hasn’t said/)
  await shot('pause')
  for(let i=0;i<4;i++){
    await p.click('[data-s="'+i+'"]')
    for(const k of [1,17,1000,1000000]){
      await p.selectOption('#scale',String(k))
      assert.equal(await p.locator('#pause tr.lost').count(),i)
      assert.equal(await text('#possible'),['Hint and Wait','Hint and Wait','Wait','No supplied reading'][i])
    }
  }
  await clickTab('book')
  assert.equal(await text('#charge'),'9 positions')
  await shot('gremlin')
  const books=await p.evaluate(()=>{
    let visits=0
    const size=document.getElementById('size')
    for(let n=7;n<=32;n++){
      size.value=String(n);size.dispatchEvent(new Event('input'))
      const btns=document.querySelectorAll('#tiles button:enabled')
      if(btns.length!==(n===7?0:n<=15?1:n-7))throw Error('price '+n)
      for(const btn of btns){
        btn.click()
        const values=Array.from(document.querySelectorAll('.example'),e=>e.textContent.replaceAll('·',' '))
        const [a,b]=values
        const earns=x=>x.split(/[^A-Za-z0-9_]+/).includes('gremlin')
        if(a.length!==n||b.length!==n||!earns(a)||earns(b)||[...a].filter((x,i)=>x!==b[i]).length!==1)throw Error('pair '+n)
        visits++
      }
    }
    return visits
  })
  assert.equal(books,297)
  await clickTab('pair')
  await shot('pair')
  for(let i=1;i<=4;i++){
    await p.click('[data-d="'+i+'"]')
    assert.equal(await text('#labels'),['1 or 9','1 or 9','9','None'][i-1])
    assert.deepEqual(await p.locator('#alive tr td:first-child').allTextContents(),[['1','9'],['52','43'],['43'],['No row passes both checks.']][i-1])
  }
  const vals=await p.evaluate(()=>{
    const answers=[]
    for(let j=1;j<=24;j++){
      const depth=document.getElementById('depth')
      depth.value=j
      depth.dispatchEvent(new Event('input'))
      const [a,b,q]=ties[j-1]
      if(a%17n!==1n||b%17n!==9n||a>=q||b>=q||a===b||q!==17n**BigInt(j)||
           amount(a)%q!==amount(b)%q||fitted(a)%q!==fitted(b)%q)throw Error('lift '+j)
      answers.push([a.toString(),b.toString()])
    }
    return answers
  })
  assert.deepEqual(vals.slice(0,4),[['1','9'],['52','43'],['919','1488'],['79527','26053']])
  await clickTab('prime')
  const flags=await p.evaluate(()=>{
    const selector=document.getElementById('gap'),checks=[]
    for(const entry of selector.options){
      selector.value=entry.value;primes()
      const [k,p]=selector.value.split(',').map(Number)
      const selected=Array.from(document.querySelectorAll('#triangle .selected span'),s=>Number(s.textContent))
      selected.forEach((z,j)=>{
        const mod=BigInt(p)
        if((sets(p-1-j,k)*2n**BigInt(j)-BigInt(z))%mod!==0n)throw Error('triangle')
      })
      checks.push([k,document.getElementById('missing').textContent,document.getElementById('rescue').textContent])
    }
    return checks
  })
  assert.equal(flags[0][1],'17')
  assert.equal(flags[1][1],'25, 26, 27')
  assert.match(flags[2][2],/bring back 9/)
  assert.match(flags[3][2],/bring back 9/)
  for(const width of [320,360,540,820,1150]){
    await p.setViewportSize({width,height:860})
    for(const id of ['pause','book','pair','prime']){
      await clickTab(id)
      await p.evaluate(()=>document.querySelectorAll('details').forEach(d=>d.open=true))
      await fit()
      await p.evaluate(()=>document.querySelectorAll('details').forEach(d=>d.open=false))
      if(id==='pair'&&width===360){await p.click('[data-d="3"]');await shot('mobile')}
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS',books,'gremlin witnesses, 16 conversations, all 4 subrecords, 24 lifts, 7 triangles and 5 viewport widths offline.')
  assert.deepEqual(errors,[])
 } finally {await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
