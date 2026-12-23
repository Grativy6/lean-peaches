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
  const read=f=>JSON.parse(require('node:fs').readFileSync(path.join(__dirname,f),'utf8'))
  const standard=read('tables.json'),short=read('inside.json')
  const hash=s=>require('node:crypto').createHash('sha256').update(s,'ascii').digest('hex')
  assert.equal(await text('#queries'),'7,852')
  assert.equal(await text('#tail'),'238')
  assert.match(await text('#price'),/83,992/)
  await shot('desk')
  await p.click('#hits button')
  assert.match(await text('#reading'),/Row 35 .*34 trailing zeros.*wins/)
  await p.click('#later')
  assert.equal(await text('#tick'),'Level 6 / 28')
  await p.click('#earlier')
  assert.equal(await text('#tick'),'Level 5 / 28')
  await p.click('#long')
  assert.match(await text('#overflow'),/^986 outside/)
  assert.equal(await text('#queries'),'8,838')
  await p.click('#trap')
  assert.equal(await text('#hits'),'723')
  assert.match(await text('#reading'),/^Row 23 .*11 trailing zeros.*wins/)
  await shot('trap')
  await p.click('#strip button:nth-child(2)')
  assert.match(await text('#reading'),/Row 15 .*6 trailing zeros.*does not win/)
  await p.click('#prev')
  assert.equal(await text('#where'),'Branch 1 of 2')
  await p.click('#next')
  assert.equal(await text('#where'),'Branch 2 of 2')
  const box=await p.locator('#plot').boundingBox()
  await p.mouse.click(box.x+11,box.y+box.height/2)
  assert.equal(await text('#tick'),'Level 0 / 3')
  await p.locator('#level').press('End')
  assert.equal(await text('#tick'),'Level 3 / 3')
  await p.click('[data-k="16"]')
  assert.match(await text('#hitNote'),/In this range/)
  assert.match(await text('#scope'),/^Window only/)
  await p.click('summary')
  await p.click('summary')
  for(const clip of [true,false]){
    let blob='',queries=0
    const table=clip?short:standard
    await p.click(clip?'#short':'#long')
    for(const c of table.cases){
      await p.selectOption('#k',String(c.k))
      const result=await p.evaluate(()=>{
        const v=data,ds=[],n=[...v.asked.keys()],y=[...v.asked.values()]
        const tag=x=>x.z*2+Number(x.yes)
        ds.push('case '+v.k+' '+v.stop+(v.clip?' '+v.slots:''))
        if(!v.clip)v.levels.forEach((level,d)=>{
          ds.push('level '+d)
          for(const c of level.slice().sort((x,y)=>x.r-y.r))ds.push('cache '+c.r+' '+c.vals.map(tag).join(','))
        })
        ds.push('rows '+n.join(','))
        if(v.clip)ds.push('flags '+y.filter(x=>x.z===null).map(x=>Number(x.yes)).join(','))
        else ds.push('tags '+y.map(tag).join(','))
        ds.push('hits '+v.hits.map(x=>x.n).join(','))
        return [ds.join('\n')+'\n',v.asked.size,v.bits,Math.max(...n),v.bill,v.outside]
      })
      blob+=result[0];queries+=result[1]
      assert.deepEqual(result.slice(1),[c.queries,c.bits,c.maxRow,clip?c.totalBits:c.queries*c.bits,clip?0:c.beyond])
      assert.equal(await text('#queries'),c.queries.toLocaleString('en-US'))
      assert.deepEqual(await p.locator('#hits button').allTextContents(),c.hits.map(x=>x.toLocaleString('en-US')))
      await fit()
    }
    assert.equal(hash(blob),table.trace_sha256)
    console.log('PASS',table.cases.length,clip?'inside':'standard',queries,'rows',hash(blob))
  }
  for(const width of [320,375,720,768,950]){
    await p.setViewportSize({width,height:836})
    await p.click('#short')
    for(const k of [1,3,17,23]){
      await p.selectOption('#k',String(k))
      await fit()
      assert.ok(await p.evaluate(()=>{
        const blocks=[...document.querySelectorAll('.stats>div')]
        return blocks.every(n=>n.scrollWidth<=n.clientWidth+1)
      }),[width,k,'overfull stat'].join(' '))
      if(width===375&&k===17)await shot('phone')
    }
  }
  console.log('PASS controls, trap, five additional widths and offline resources')
  assert.deepEqual(errors,[])
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
