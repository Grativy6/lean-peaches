'use strict'
const {chromium}=require('playwright'),{pathToFileURL}=require('node:url')
const assert=require('node:assert/strict'),path=require('node:path')
;(async()=>{
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const p=await browser.newPage({offline:true})
  const errors=[]
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  p.on('pageerror',e=>errors.push(String(e)))
  p.setDefaultTimeout(7000)
  await p.goto(pathToFileURL(process.argv[2]||path.join(__dirname,'index.html')).href)
  assert.equal(await p.textContent('#howmany'),'1 of 3,150 still looks like zero')
  assert.equal(await p.textContent('#board'),'?00000000000000')
  await p.click('#see')
  assert.equal(await p.textContent('#board'),'100000000000000')
  assert.equal(await p.textContent('#howmany'),'0 of 3,150 still look like zero')
  await p.click('#restore')
  const checks=await p.evaluate(()=>{
    const lost=[],totals=[]
    for(let i=0;i<10;i++)for(let j=0;j<315;j++){
      const v=all[i][j]
      if(!(v%16384))lost.push([proof.seeds[i],j,v])
      if(v===0)throw Error('zero pivot')
    }
    for(let n=1;n<=15;n++){
      $('#precision').value=String(n);$('#precision').dispatchEvent(new Event('input'))
      const count=all.flat().filter(x=>(x&((1<<n)-1))===0).length
      if(!$('#howmany').textContent.startsWith(fmt(count)+' of'))throw Error('counts')
      totals.push(count)
    }
    return {lost,totals}
  })
  assert.deepEqual(checks.lost,[[21,21,16384]])
  for(let i=0;i<10;i++){
    await p.locator('#branchRow button').nth(i).click()
    assert.match(await p.textContent('#readout'),/still reads zero/)
    await p.locator('#precision').press('ArrowRight')
    assert.match(await p.textContent('#readout'),/Visible remainder/)
  }
  console.log('PASS all pivots by depth and ten row controls',checks.totals)
  await p.click('#restore')
  const ref=require('./odd.json')
  await p.click('#odd summary')
  for(const r of ref){
    await p.selectOption('#oddK',String(r.k))
    const test=await p.evaluate(k=>{
      const {bound,rows,hits}=oddScan(k)
      return {k,bound:String(bound),rows,hits:hits.map(String)}
    },r.k)
    assert.deepEqual(test,r)
    assert((await p.textContent('#oddResult')).includes(BigInt(r.bound).toLocaleString('en-US')))
  }
  console.log('PASS 10 odd-limit calculations compared with Python')

  const checkLabel=async value=>assert.equal(await p.textContent('#bits'),value.toString(2).padStart(21,'0'))
  await checkLabel(1048575)
  await p.click('#flip');await checkLabel(1048576)
  await p.click('#clear');await checkLabel(0)
  await p.locator('#buttons button').first().click();await checkLabel(1)
  await p.click('#ten');await checkLabel(1048575)
  const hash=require('node:crypto').createHash('sha256')
  const csv=process.argv[3]?require('node:fs').readFileSync(process.argv[3],'utf8').trimEnd().split(/\r?\n/):null
  if(csv)assert.equal(csv.length,512)
  for(let j=0;j<512;j+=16){
    const lines=await p.evaluate(j=>{
      const lines=[]
      for(let k=j;k<j+16;k++){
        const out=[]
        for(let i=0;i<4096;i++){
          const mask=4096*k+i,x=encode(mask)
          if((x===1048576)===(encode(mask^2097151)===1048576))throw Error('complements')
          out.push(x)
        }
        lines.push(out.join(','))
      }
      return lines
    },j)
    if(csv)assert.deepEqual(lines,csv.slice(j,j+16))
    hash.update(lines.join('\n')+'\n')
  }
  const digest=hash.digest('hex')
  assert.equal(digest,'4756ed286fb2cfd7e7457e01e280666e02349f997fdd0f2d4bc931280d5870d7')
  console.log('PASS 2,097,152 sender outputs and all complements',digest)
  await p.click('[href="#why"]')
  assert(await p.locator('#why p').first().isVisible())
  await p.click('#why summary')
  // Reference uses addition only. Start at n=0, increase n by Pascal's rule.
  const ledger=await p.evaluate(()=>{
    const a=document.querySelector('#n'), b=document.querySelector('#k')
    const row=Array(11).fill(1n), hits=row.map(()=>[])
    function number(id){return BigInt(document.querySelector(id).textContent.replace(/\D/g,''))}
    const widths=x=>x===1n?0:(x-1n).toString(2).length
    for(let n=0;n<=2048;n++){
      if(n)for(let j=10;j>0;j--)row[j]+=row[j-1]
      for(let k=0;k<=10;k++){
        b.value=String(k);a.value=String(n);a.dispatchEvent(new Event('input'))
        const g=row[k]+(n>k?1n:0n)
        const [u,v]=document.querySelector('#cost').textContent.match(/\d+/g).map(Number)
        if(number('#legal')!==row[k]||number('#guarded')!==g||
           u!==widths(row[k])||v!==widths(g)||document.querySelector('#answer').classList.contains('bad'))
          throw Error('row '+n+' limit '+k)
        if(u<v)hits[k].push(n)
      }
    }
    return [hits[0].length,...hits.slice(1)]
  })
  assert.deepEqual(ledger,[2048,[3,7,15,31,63,127,255,511,1023,2047],[5,90],[7,23],[9],[11],[13],[15],[17],[19],[21]])
  console.log('PASS 22,539 calculator cases vs addition, limits 0–10 through 2,048 runs')
  for(let k=0;k<11;k++){
    await p.click('[data-k="'+k+'"]')
    assert.equal(await p.inputValue('#k'),String(k))
    const [u,v]=(await p.textContent('#cost')).match(/\d+/g).map(Number)
    assert.equal(v,u+1)
  }
  for(const width of [320,375,780,1160]){
    await p.setViewportSize({width,height:900})
    await p.fill('#n','9'.repeat(120))
    assert(await p.locator('#cost').isVisible())
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
  }
  for(const x of ['','-1','09.0','12x','9'.repeat(121)]){
    await p.fill('#n',x);assert.equal(await p.locator('#cost').count(),0)
    assert.equal(await p.locator('#answer.bad').count(),1)
  }
  await p.selectOption('#k','1')
  await p.fill('#n',String((1n<<342n)-1n))
  assert.equal(await p.textContent('#cost'),'342 bits → 343 bits')
  await p.click('[data-k="10"]')
  assert.equal(await p.textContent('#cost'),'20 bits → 21 bits')
  assert.deepEqual(errors,[])
  console.log('PASS eleven examples, four widths, invalid input, 342-bit boundary, no network')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
