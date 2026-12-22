'use strict'
const assert = require('node:assert/strict')
const { chromium } = require('playwright')
const { pathToFileURL } = require('node:url')
const path = require('node:path')
const crypto = require('node:crypto')
const hashes = require('./labels.json')
const counts = require('./nine/counts.json')

async function main() {
  const browser = await chromium.launch({ channel: 'chrome', headless: true })
  try {
    const p = await browser.newPage({offline: true})
    const errors = []
    p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
    p.on('pageerror',e=>errors.push(String(e)))
    p.setDefaultTimeout(10000)
    const here = pathToFileURL(path.join(__dirname,'index.html')).href
    await p.goto(here)
    let total = 0
    for(const {n,k,sha256,labels} of hashes) {
      await p.selectOption('#exampleK',String(k))
      assert.equal(await p.locator('#buttons button').count(),n)
      assert.equal(await p.textContent('#bits'),'0'+'1'.repeat(n-1))
      await p.click('#flip')
      assert.equal(await p.textContent('#bits'),'1'+'0'.repeat(n-1))
      await p.click('#clear')
      assert.equal(await p.textContent('#bits'),'0'.repeat(n))
      await p.locator('#buttons button').first().click()
      assert.equal(parseInt(await p.textContent('#bits'),2),1)
      const list = await p.evaluate(({k,labels})=>{
        const out=[]
        for(let i=0;i<labels;i++) out.push(encode(i,k)[0])
        return out
      },{k,labels})
      const hash=crypto.createHash('sha256').update(list.join(',')+'\n').digest('hex')
      assert.equal(hash,sha256)
      for(let i=0;i<labels/2;i++)assert.notEqual(list[i]===labels/2,list[labels-1-i]===labels/2)
      total+=labels
    }
    assert.equal(total,699050)
    console.log('PASS',total,'sender labels against Lean and all halfway complements')
    assert.deepEqual(await p.evaluate(()=>candidates.map(({n,m})=>[n,String(m)])),counts)
    assert.match(await p.textContent('#comparison'),/19 and 27 still match/)
    await p.click('#wide')
    assert.match(await p.textContent('#comparison'),/3 reads.*stands alone/)
    await p.click('#secondWay')
    assert.match(await p.textContent('#comparison'),/3 reads.*stands alone/)
    await p.click('#low')
    assert.match(await p.textContent('#comparison'),/4 reads.*stands alone/)
    await p.click('#hide')
    assert.match(await p.textContent('#comparison'),/50 candidates/)
    await p.click('#rows summary')
    assert.equal(await p.locator('#alternatives button').count(),50)
    await p.locator('#alternatives button').last().click()
    assert.match(await p.textContent('#other'),/7,559/)
    await p.click('#tie')
    await p.locator('#places button').nth(17).click()
    assert.match(await p.textContent('#comparison'),/4 reads.*stands alone/)
    await p.click('#rows summary')
    const probes=await p.evaluate(()=>{
      const wins=[]
      for(let i=0;i<20;i++)for(let j=i+1;j<20;j++)for(let l=j+1;l<20;l++){
        const mask=(1<<i)|(1<<j)|(1<<l)
        if(candidates.filter(r=>matches(r.m,mask)).length===1)wins.push([i+1,j+1,l+1])
      }
      return wins
    })
    assert.deepEqual(probes,[[8,11,20],[12,18,20]])
    console.log('PASS 50 rows, all 1,140 triples among the low twenty positions')
    for(let k=0;k<10;k++){
      await p.click('[data-k="'+k+'"]')
      const [a,b]=(await p.textContent('#cost')).match(/\d+/g).map(Number)
      assert.equal(b,a+1)
    }
    const ledger=await p.evaluate(()=>{
      const row=Array(10).fill(1n), hits=row.map(()=>[])
      const width=x=>x===1n?0:(x-1n).toString(2).length
      for(let n=0;n<=2048;n++){
        if(n)for(let j=9;j>0;j--)row[j]+=row[j-1]
        for(let k=0;k<=9;k++){
          $('#k').value=String(k);$('#n').value=String(n);update()
          const costs=$('#cost').textContent.match(/\d+/g).map(Number)
          const legal=BigInt($('#legal').textContent.replace(/\D/g,''))
          const guard=BigInt($('#guarded').textContent.replace(/\D/g,''))
          if(legal!==row[k]||guard!==row[k]+BigInt(n>k)||costs[0]!==width(legal)||
             costs[1]!==width(guard)||$('#answer.bad'))throw Error('count '+n+' / '+k)
          if(costs[1]>costs[0])hits[k].push(n)
        }
      }
      return [hits[0].length,...hits.slice(1)]
    })
    assert.deepEqual(ledger,[2048,[3,7,15,31,63,127,255,511,1023,2047],[5,90],[7,23],[9],[11],[13],[15],[17],[19]])
    console.log('PASS 20,490 calculator inputs against addition-only recurrence')
    for(const x of ['','-1','09.0','12x','9'.repeat(121)]){
      await p.fill('#n',x)
      assert.equal(await p.locator('#cost').count(),0)
    }
    await p.selectOption('#k','1')
    await p.fill('#n',String((1n<<342n)-1n))
    assert.equal(await p.textContent('#cost'),'342 bits → 343 bits')
    async function fits() {
      for(const width of [320,375,800,1140]){
        await p.setViewportSize({width,height:860})
        assert(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),p.url()+' at '+width)
      }
    }
    await p.selectOption('#k','9')
    await p.fill('#n','9'.repeat(120))
    await fits()
    for(const sub of ['four','five','six','seven','eight']){
      await p.click('#paths a[href="'+sub+'/index.html"]')
      await p.waitForURL('**/'+sub+'/index.html')
      await fits()
      if(sub==='four'||sub==='six'){
        const good=await p.evaluate(isSix=>{
          let count=0
          for(let r=0;r<(isSix?6:4);r++)for(let j=0;j<(isSix?15:3);j++){
            if(test(r,j,false).wrong||!test(r,j,true).wrong||test(r,j,false).good!==(isSix?45:18))return -1
            count++
          }
          return count
        },sub==='six')
        assert.equal(good,sub==='six'?90:12)
      }else if(sub==='five'){
        await p.click('#clear')
        assert.equal(await p.locator('#scan .match').count(),5)
        await p.click('#reset')
        assert.equal(await p.locator('#scan .match').count(),1)
      }else if(sub==='seven'){
        assert.deepEqual(await p.locator('#choices button.hit').allTextContents(),['41'])
        await p.click('#win')
        assert.equal(await p.locator('#choices button.hit').count(),0)
      }else{
        assert.equal(await p.textContent('#howmany'),'3 of 2,520 still look like zero')
        await p.click('#see')
        assert.equal(await p.textContent('#howmany'),'0 of 2,520 still look like zero')
        assert.equal(await p.evaluate(()=>all.flat().filter(x=>x===0).length),0)
      }
      await p.click('a[href="../index.html"]')
      await p.waitForURL(here)
    }
    assert.deepEqual(errors,[])
    console.log('PASS all six pages offline, four viewport widths, five return links and prior experiments')
  }finally{await browser.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1})
