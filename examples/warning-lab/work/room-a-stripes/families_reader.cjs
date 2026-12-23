'use strict'
// Exercise the panels offline and check every displayed prefix with
// direct integer binomials, separately from the browser's odd factors.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'families.html'),source=path.join(dir,'ones-replay.json')
const report=JSON.parse(fs.readFileSync(source),(_,x,c)=>typeof x==='number'&&!Number.isSafeInteger(x)?BigInt(c.source):x)
const widths=[320,340,390,420,460,580,581,720,721,820,900,901,960,961,1152]
const fmt=n=>n.toLocaleString('en-US')
const pow=n=>1n<<BigInt(n)
function direct(k,A,steps){
  let c=1n,z=0n,den=1n
  const mask=pow(steps+40)-1n
  for(let i=0n;i<BigInt(steps+40);i++){
    if(i>0n)c=c*(k+1n-i)/i
    let d=A-i,f=pow(40)
    while(!(d&1n)){f/=2n;d/=2n}
    assert.ok(f)
    z=(d*z+den*f*((i%2n?-c:c)<<i))&mask
    den=den*d&mask
  }
  assert.equal(z%pow(steps+38),0n)
}
async function run(){
 const browser=await chromium.launch({headless:true,channel:'chrome'})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const views=await page.evaluate(()=>{
   const out=[]
   const get=id=>document.getElementById(id)
   for(const base of get('bases').children)for(const parity of get('parities').children){
     base.click();parity.click()
     for(let i=0;i<=60;i++){
      get('length').value=i;get('length').dispatchEvent(new Event('input'))
      if(get('minus').disabled!==(i===0)||get('plus').disabled!==(i===60))throw Error('step controls')
      const cards=Array.from(document.querySelectorAll('#cards article'),(card,j)=>({
       header:card.querySelector('h3').textContent,
       info:Array.from(card.querySelectorAll('dd'),f=>f.textContent),
       flag:card.querySelector('.chip').textContent,low:get('numbers').children[j].innerText,
       z:String(arithmetic(a,n+j)[bit].z)
      }))
      out.push([+base.dataset.a,+parity.dataset.b,40+i,cards,get('headline').textContent,
       Array.from(get('bits').children,row=>Array.from(row.querySelectorAll('span'),v=>[v.textContent,v.className]))])
     }
   }
   get('reset').click();get('plus').click()
   if(get('level').textContent!=='1')throw Error('plus')
   get('minus').click()
   if(get('level').textContent!=='0')throw Error('reset')
   return out
  })
  const seen=new Set()
  assert.equal(views.length,366)
  for(const [a,bit,n,cards,headline,cells] of views){
   const addresses=[]
   for(const [j,card] of cards.entries()){
    const record=report.rows.find(r=>r.a===a&&r.n===n+j),ref=record.sides[bit]
    addresses.push(BigInt(card.z))
    assert.equal(card.header,fmt(record.A))
    assert.deepEqual(card.info,[ref.D,ref.W,ref.need].map(fmt))
    assert.equal(card.flag,ref.transfer?'3 of 4 extensions lose':'All extensions lose')
    assert.ok(card.low.includes(fmt(ref.ticket))&&card.low.includes(ref.bits+' bits'))
    const k=BigInt(card.z)
    assert.equal(k%pow(ref.bits),BigInt(ref.ticket))
    const key=[bit,a,n+j].join('/')
    if(!seen.has(key)){direct(k,BigInt(record.A),n+j+20);seen.add(key)}
   }
   const e=report.rows.find(r=>r.a===a&&r.n===n).sides[bit].shared
   assert.equal(headline,e+' low bits agree')
   assert.equal((addresses[0]^addresses[1])%pow(e+1),pow(e))
   for(const [j,row] of cells.entries()){
    assert.equal(row.length,8)
    for(const [i,[t,c]] of row.entries()){
      const pos=e+2-i
      assert.equal(t,j?String((addresses[j-1]>>BigInt(pos))&1n):String(pos))
      assert.equal(c,i===2?'diff':i<2?'':'same')
    }
   }
  }
  assert.equal(seen.size,372)
  for(const width of widths){
   await page.setViewportSize({width,height:800})
   const leaks=await page.evaluate(()=>{
    const bad=[]
    for(const v of document.querySelectorAll('details'))v.open=true
    for(const base of document.getElementById('bases').children)
      for(const parity of document.getElementById('parities').children){
       base.click();parity.click()
       for(const x of [0,1,15,40,60]){
        const slider=document.getElementById('length')
        slider.value=x;slider.dispatchEvent(new Event('input'))
        for(const el of document.querySelectorAll('body,main,article,dd,section,button,#comparison,#bits,details,footer')){
         if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)bad.push([base.dataset.a,x,el.id||el.tagName])
        }
       }
      }
    document.querySelectorAll('details').forEach((node,i)=>node.open=i===0)
    return bad
   })
   assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,3)))
   if(process.argv[2]&&[340,820,1152].includes(width)){
    await page.evaluate(w=>{
     a=w===820?650:394;bit=w===820?1:0;n=w===340?100:w===820?41:40;render();scrollTo(0,0)
    },width)
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),await page.screenshot({fullPage:true}),{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 366 neighboring views, 372 input prefixes checked by direct binomials, all controls, '+widths.length+' widths, offline.')
  const files=[html,__filename,source,path.join(__dirname,'ones_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),createHash('sha256').update(fs.readFileSync(f)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
