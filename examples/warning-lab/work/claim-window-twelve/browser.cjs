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
  assert.equal(await p.textContent('#howmany'),'1 of 41,580 still looks like zero')
  assert.equal(await p.textContent('#board'),'?0000000000000000000')
  await p.click('#see')
  assert.equal(await p.textContent('#board'),'10000000000000000000')
  assert.equal(await p.textContent('#howmany'),'0 of 41,580 still look like zero')
  await p.click('#restore')
  await p.click('#three')
  assert.equal(await p.locator('#shortcuts button').count(),3)
  await p.locator('#shortcuts button').first().click()
  assert.equal(await p.inputValue('#root'),'0')
  await p.click('#one')
  assert.equal(await p.textContent('#shortcuts'),'25 / 25')
  await p.fill('#oddpart','3465')
  assert.match(await p.textContent('#readout'),/whole number/)
  await p.click('#restore')
  const checks=await p.evaluate(()=>{
    const lost=[],totals=[]
    for(let i=0;i<12;i++)for(let j=0;j<3465;j++){
      const v=all[i][j]
      if(!(v%524288))lost.push([proof.seeds[i],j,v])
      if(v===0)throw Error('zero pivot')
    }
    for(let n=1;n<=20;n++){
      $('#precision').value=String(n);$('#precision').dispatchEvent(new Event('input'))
      const count=all.flat().filter(x=>(x&((1<<n)-1))===0).length
      if(!$('#howmany').textContent.startsWith(fmt(count)+' of'))throw Error('counts')
      totals.push(count)
    }
    return {lost,totals}
  })
  assert.deepEqual(checks.lost,[[25,25,524288]])
  for(let i=0;i<12;i++){
    await p.locator('#branchRow button').nth(i).click()
    assert.match(await p.textContent('#readout'),/still reads zero/)
    await p.locator('#precision').press('ArrowRight')
    assert.match(await p.textContent('#readout'),/Visible remainder/)
  }
  console.log('PASS all pivots by depth and twelve row controls',checks.totals)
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

  const checkLabel=async value=>assert.equal(await p.textContent('#bits'),value.toString(2).padStart(25,'0'))
  await checkLabel(16777215)
  await p.click('#flip');await checkLabel(16777216)
  await p.click('#clear');await checkLabel(0)
  await p.locator('#buttons button').first().click();await checkLabel(1)
  await p.click('#twelve');await checkLabel(16777215)
  const hash=require('node:crypto').createHash('sha256')
  let rank=0
  for(let j=0;j<8192;j+=64){
    const {lines,next}=await p.evaluate(({j,rank})=>{
      const lines=[]
      for(let k=j;k<j+64;k++){
        const out=[]
        for(let i=0;i<4096;i++){
          const mask=4096*k+i,x=encode(mask)
          if((x===16777216)===(encode(mask^33554431)===16777216))throw Error('complements')
          // Independently enumerate masks in numeric order. Count the set
          // positions directly, without consulting the table of block sizes.
          let weight=0
          for(let remaining=mask;remaining;remaining&=remaining-1)weight++
          const expected=weight>12?16777216:rank++
          if(x!==expected)throw Error('mask '+mask+' expected '+expected+' got '+x)
          out.push(x)
        }
        lines.push(out.join(','))
      }
      return {lines,next:rank}
    },{j,rank})
    rank=next
    hash.update(lines.join('\n')+'\n')
  }
  assert.equal(rank,16777216)
  console.log('PASS exact ordered enumeration of 16,777,216 legal labels and all overflow inputs')
  const digest=hash.digest('hex')
  assert.equal(digest,'3003810b4088fcaf413253e041fc9a4ee933fc2b1c25aa725d532e6aea4e30b2')
  console.log('PASS 33,554,432 sender outputs and all complements',digest)
  await p.click('[href="#why"]')
  assert(await p.locator('#why p').first().isVisible())
  await p.click('#why summary')
  // Reference uses addition only. Start at n=0, increase n by Pascal's rule.
  const ledger=await p.evaluate(()=>{
    const a=document.querySelector('#n'), b=document.querySelector('#k')
    const row=Array(13).fill(1n), hits=row.map(()=>[])
    function number(id){return BigInt(document.querySelector(id).textContent.replace(/\D/g,''))}
    const widths=x=>x===1n?0:(x-1n).toString(2).length
    for(let n=0;n<=2048;n++){
      if(n)for(let j=12;j>0;j--)row[j]+=row[j-1]
      for(let k=0;k<=12;k++){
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
  assert.deepEqual(ledger,[2048,[3,7,15,31,63,127,255,511,1023,2047],[5,90],[7,23],[9],[11],[13],[15],[17],[19],[21],[23],[25]])
  console.log('PASS 26,637 calculator cases vs addition, limits 0–12 through 2,048 runs')
  for(let k=0;k<13;k++){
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
  await p.click('[data-k="12"]')
  assert.equal(await p.textContent('#cost'),'24 bits → 25 bits')
  assert.deepEqual(errors,[])
  console.log('PASS thirteen examples, four widths, invalid input, 342-bit boundary, no network')
 }finally{await browser.close()}
})().catch(err=>{console.error(err);process.exitCode=1})
