'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'intervals.html')
const source=path.join(root,'interval-check.json'),earlier=path.join(root,'counts.txt')
const history=path.join(root,'frontier-check.json')
const ref=JSON.parse(fs.readFileSync(source))
const front=JSON.parse(fs.readFileSync(history)).addresses.find(g=>g.a===10)
const short=fs.readFileSync(earlier,'utf8').trim().split(/\r?\n/).map(
 row=>row.split(/\s+/).map(Number)).filter(([n])=>n>=46&&n<=91)
const widths=[320,340,390,440,441,520,680,681,758,820,900,1152]
const fmt=n=>n.toLocaleString('en-US')

function trail(k){
 const data=front.detail[front.first.indexOf(k%128)]
 if(!data)return []
 const out=[]
 for(let j=0;j<5;j++){
   const q=2**(7+2*j)
   const [_,a,options]=data[j].rows.find(([x])=>x===k%q)
   const mark=options[Math.floor(k/q)%4][1]
   out.push([8+j,a])
   if(['lost','divided'].includes(mark)){
     assert.equal(mark,k===78?'lost':'divided')
     return out
   }
 }
 throw Error('path incomplete')
}
async function run(){
 assert.equal(ref.data.length,46)
 assert.equal(short.length,46)
 const expected=short.map(([k,n,v,d],i)=>{
   const [x,m,w,e,_,unresolved]=ref.data[i]
   assert.equal(k,46+i);assert.equal(x,6062+i);assert.equal(unresolved,0)
   assert.equal(x%128,k)
   assert.equal(x-m,i===0||i===45?2:0)
   assert.equal(k-n,i===0||i===45||i===32?2:0)
   return [k,n,v,d,x,m,w,e]
 })
 assert.equal(ref.data.reduce((s,row)=>s+row[4],0),15223208)
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  assert.deepEqual(await page.evaluate(()=>rows),expected)
  const shown=await page.evaluate(()=>{
    const out=[]
    for(let i=0;i<46;i++){
      const pair=[]
      for(const [id,track] of [['a','early'],['b','late']]){
        const btn=$(track).children[i];btn.click()
        if(+$('index').value!==i||btn.getAttribute('aria-pressed')!=='true')throw Error('selection')
        pair.push([btn.className,$('label').textContent,$(id).querySelector('strong').textContent,
          $(id).querySelector('.hint').textContent,
          Array.from($(id).querySelectorAll('.path span'),node=>[+node.firstChild.textContent,+node.lastChild.textContent])])
      }
      out.push(pair)
    }
    return out
  })
  let paths=0
  shown.forEach((pair,i)=>pair.forEach(([kind,label,title,hint,nodes],j)=>{
    const [k,n,v,d]=expected[i].slice(j*4)
    assert.equal(kind,n===k?'full':'drops')
    assert.equal(label,'Same last seven bits · '+(k%128).toString(2).padStart(7,'0'))
    assert.equal(title,fmt(n)+' of '+fmt(k)+' roots')
    assert.equal(hint,fmt(v)+' disks checked · max depth '+d)
    assert.deepEqual(nodes,trail(k))
    if(nodes.length)paths++
  }))
  assert.equal(paths,4)
  await page.click('#left');assert(await page.isDisabled('#prev'))
  await page.click('#right');assert(await page.isDisabled('#next'))
  await page.click('#wall');assert.equal(await page.inputValue('#index'),'13')
  await page.click('#record');assert.equal(await page.inputValue('#index'),'32')
  await page.click('#prev');assert.equal(await page.inputValue('#index'),'31')
  await page.click('#next');assert.equal(await page.inputValue('#index'),'32')
  await page.press('#early button[aria-pressed="true"]','ArrowLeft')
  assert.equal(await page.inputValue('#index'),'31')
  await page.press('#index','ArrowRight');assert.equal(await page.inputValue('#index'),'32')
  for(const width of widths){
    await page.setViewportSize({width,height:820})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const id of ['record','left','right','wall']){
        $(id).click()
        for(const el of document.querySelectorAll('body,main,section,details,.group,article,.path,.track,.scale,footer')){
          if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([id,el.id,el.tagName,el.className])
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        $(w===820?'wall':'record').click()
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 92 counts, four paths, both selectors, keyboard and range, '+widths.length+' widths, offline.')
  const files=[html,__filename,source,earlier,history,path.join(__dirname,'interval_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
