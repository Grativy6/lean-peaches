'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'width.html'),files=['stride-check.json','tie-check.json'].map(n=>path.join(root,n))
const [ref,tie]=files.map(file=>JSON.parse(fs.readFileSync(file)))
for(const saved of [ref,tie])for(const [name,h] of Object.entries(saved.sha256))assert.equal(sha(path.resolve(root,'../..',name)),h)
const widths=[320,340,360,390,441,500,560,640,641,750,820,960,1152]
const fmt=x=>x.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try {
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const cases=new Set(ref.boundary.map(r=>r[0]))
  for(let p=7;p<=19;p++)for(let u=-1;u<=1;u++)cases.add(2**p+u)
  const values=Array.from(cases)
  const checks=await page.evaluate(ns=>{
    const out=ns.map(n=>{
      $('digits').value=n;$('form').requestSubmit()
      return [$('newExp').textContent,$('oldExp').textContent,$('max').textContent,
          $('pair').textContent,$('free').style.width,$('held').style.width]
    })
    for(const id of ['m','v'])for(const b of document.querySelectorAll('[data-'+id+']')){
      b.click()
      if(b.getAttribute('aria-pressed')!=='true')throw Error('preset')
    }
    const saved=$('newExp').textContent
    for(const s of ['','-1','0','90','1000001','2e2','1,000','91.5']){
      $('digits').value=s;$('form').requestSubmit()
      if($('digits').getAttribute('aria-invalid')!=='true'||!$('alert').textContent||$('newExp').textContent!==saved)
        throw Error('invalid input '+s)
    }
    return out
  },values)
  for(const [i,n] of values.entries()){
    const [high,old,max,row,w,r]=checks[i]
    const limit=n-(3*(BigInt(n).toString(2).length-1)+10)
    assert.equal(high,fmt(limit)+' of '+fmt(n))
    assert.equal(old,fmt(Math.floor(n/3))+' of '+fmt(n))
    assert.equal(max,'2'+fmt(limit)+(limit<=100?' = '+fmt(2n**BigInt(limit)):''))
    assert(row.includes('2'+fmt(n)+'t + 1'))
    assert(Math.abs(parseFloat(w)-100*limit/n)<0.001)
    assert(Math.abs(parseFloat(r)+parseFloat(w)-100)<0.001)
    for(const a of ref.boundary)if(a[0]===n)assert.equal(a[3],limit)
  }
  await page.fill('#digits','91');await page.press('#digits','Enter')
  assert.equal(await page.getAttribute('#digits','aria-invalid'),null)
  await page.click('#tabB')
  const first=await page.textContent('#yes strong'),second=await page.textContent('#no strong')
  for(const [n,title] of [[244,first],[1012,second]]){
    const [k,v,h]=tie.walks.find(w=>w[0]===n)
    assert.equal(v,21);assert.equal(title,fmt(k-h)+' of '+fmt(k)+' roots')
  }
  assert.deepEqual(tie.walks.at(-1)[3],[[18,12,2]])
  const choices=await page.evaluate(()=>{
    const out=[]
    for(let v=19;v<=147;v++){
      $('order').value=v;$('order').dispatchEvent(new Event('input'))
      const pair=['exact','continue'].map(id=>Array.from($(id).querySelectorAll('strong,p'),node=>node.textContent))
      out.push([$('digitsSeen').textContent,...pair])
    }
    return out
  })
  for(const [i,[extra,x,k,v,y]] of tie.rows.entries()){
    const [label,yes,more]=choices[i]
    assert.equal(label,v+' zeros')
    assert.deepEqual(yes,[v+' zeros','k = '+fmt(BigInt(k)),'x = '+fmt(BigInt(x))])
    assert.deepEqual(more.slice(1),['k = '+fmt(20n+32n*BigInt(y)),'x = '+fmt(BigInt(y))])
    assert(parseInt(more[0])>v)
    assert.equal((BigInt(x)-BigInt(y))**2n,4n**BigInt(extra))
  }
  assert(await page.isDisabled('#next'))
  await page.click('#prev');assert.equal(await page.inputValue('#order'),'146')
  await page.click('[data-v="19"]');assert(await page.isDisabled('#prev'))
  await page.click('#next');assert.equal(await page.inputValue('#order'),'20')
  for(const width of widths){
   await page.setViewportSize({width,height:820})
   const leaks=await page.evaluate(()=>{
    const out=[]
    for(const el of document.querySelectorAll('details'))el.open=true
    for(const key of [91,127,128,262144,1000000,'21','147']){
     const second=typeof key==='string'
     tab(second)
     if(second)showTie(+key);else showWidth(key)
     for(const el of document.querySelectorAll('body,main,section,article,form,details,nav,button,footer,.panel,.rail,#max,#count,#choices')){
      if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([key,el.id,el.tagName,el.className])
     }
    }
    for(const el of document.querySelectorAll('details'))el.open=false
    return out
   })
   assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
   if(process.argv[2]&&[340,820,1152].includes(width)){
    await page.evaluate(w=>{
      tab(w!==1152);showWidth(91);showTie(w===340?147:21)
      document.activeElement.blur();window.scrollTo(0,0)
    },width)
    const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
    if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
    else fs.writeFileSync(out,shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+values.length+' widths or boundaries, 8 invalid entries, 129 orders and both digit choices, 2 control counts, '+widths.length+' screen widths, offline.')
  const reviewed=[html,__filename,...files,path.join(__dirname,'tie_check.py'),path.join(__dirname,'stride_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])reviewed.push(path.join(process.argv[2],n))
  for(const f of reviewed)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
