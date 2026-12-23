const assert=require('node:assert/strict')
const path=require('node:path')
const fs=require('node:fs')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true,viewport:{width:1120,height:960}})
  const errors=[]
  p.on('pageerror',err=>errors.push(String(err)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await p.goto(pathToFileURL(path.resolve(process.argv[2]||'index.html')).href)
  const text=sel=>p.locator(sel).textContent()
  const dir=process.argv[3]
  if(dir)await p.screenshot({path:path.join(dir,'opening.png')})
  assert.equal(await text('#packet'),'0'+'1'.repeat(28))
  await p.click('#flip')
  assert.equal(await text('#packet'),'1'+'0'.repeat(28))
  await p.click('#clear')
  assert.equal(await text('#packet'),'0'.repeat(29))
  for(let i=0;i<29;i++){
    await p.locator('#bank button').nth(i).click()
    assert.equal((await text('#packet'))[0],i<14?'0':'1')
  }
  await p.click('#bank button:last-child')
  assert.equal(await text('#packet'),'0'.repeat(29))
  await p.click('#restore')
  const rows=fs.readFileSync(path.join(__dirname,'labels.txt'),'utf8').trim().split(/\r?\n/).map(s=>s.split(' ').map(Number))
  assert.equal(rows.length,8250)
  assert.equal(new Set(rows.map(r=>r[0])).size,8250)
  await p.evaluate(rows=>{for(const [x,y]of rows)if(encode(x)!==y)throw Error('wrong mask '+x)},rows)
  console.log('PASS 8250 labeled inputs and all run controls')
  assert.match(await text('#summary'),/^Remainder 3\./)
  await p.click('#repair')
  assert.match(await text('#summary'),/^Remainder 0\./)
  await p.click('#odd')
  assert.doesNotMatch(await text('#summary'),/^Remainder 0\./)
  await p.click('#repair')
  assert.match(await text('#summary'),/^Remainder 0\./)
  await p.click('#even')
  await p.evaluate(()=>{
    const pascal=Array(15).fill(1n)
    for(let n=1;n<=75;n++){
      for(let j=14;j>0;j--)pascal[j]+=pascal[j-1]
      if(n<15)continue
      for(let k of [13,14])for(let repair of [false,true]){
        document.querySelector(k===13?'#odd':'#even').click()
        if(subtract!==repair)document.querySelector('#repair').click()
        $('#runs').value=String(n)
        $('#runs').dispatchEvent(new Event('input'))
        const rem=(k===13?45045n:840n)*(pascal[k]-BigInt(repair))%BigInt(n+1)
        if(!$('#summary').textContent.startsWith('Remainder '+rem+'.')||
           $('#ways').textContent!==fmt(pascal[k])||((k===14)===repair&&rem!==0n))throw Error('rule '+k+' '+n)
      }
    }
  })
  console.log('PASS all 244 settings of the two remainder rules by Pascal addition')
  await p.click('#two')
  assert.equal(await p.locator('#quick button').count(),2)
  assert.match(await text('#quick'),/6,949 \/ 14,107/)
  await p.click('#one')
  assert.equal(await text('#quick'),'29 / 29')
  assert.equal(await text('#pivot'),'?'+'0'.repeat(22))
  await p.click('#all')
  assert.equal(await text('#pivot'),'1'+'0'.repeat(22))
  assert.match(await text('#result'),/4,194,304/)
  const states=await p.evaluate(()=>{
    const u=Array(24).fill(0)
    for(const r of proof.codes)for(let j=0;j<45045;j++){
      const v=score(r,j)
      if(!v)throw Error('zero')
      for(let b=0;b<=23&&v%(2**b)===0;b++)u[b]++
    }
    for(let j=1;j<=23;j++){
      $('#bits').value=j; $('#bits').dispatchEvent(new Event('input'))
      if(!$('#remaining').textContent.startsWith(fmt(u[j])+' of'))throw Error('read '+j)
    }
    return u
  })
  assert.deepEqual(states,[540540,292263,146237,73015,36642,18317,9148,4724,2411,1244,626,337,155,82,50,22,15,5,5,3,2,1,1,0])
  for(const v of ['', '-1','45045','1.5']){
    await p.fill('#oddrem',v)
    assert.match(await text('#result'),/whole number/)
  }
  await p.click('#two')
  await p.locator('#quick button').first().click()
  await p.click('#one')
  await p.locator('#bits').press('ArrowRight')
  assert.equal(await p.inputValue('#bits'),'23')
  console.log('PASS 540540 pivot values, 23 precision settings, 29 / 29 and invalid input')
  await p.click('[href="#proof"]')
  assert(await p.locator('#proof p').first().isVisible())
  for(const width of [1120,890,810,610,390,320]){
    await p.setViewportSize({width,height:850})
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
    if(dir&&width===390){
      await p.locator('#depth').evaluate(el=>el.scrollIntoView())
      await p.screenshot({path:path.join(dir,'phone.png')})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS offline browser, six widths and no network requests')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
