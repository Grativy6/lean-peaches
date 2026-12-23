'use strict'
// Offline parity pairing, long exact integers, lookup and responsive checks.
// Python reference for the lookup digest, from this directory on Dust:
// python3 -B -c "import run_locator as r,json,hashlib;print(hashlib.sha256(''.join(json.dumps([k,*r.test(k)[:4]],separators=(',',':'))+'\n' for k in range(2,2050)).encode()).hexdigest())"
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'paired.html')
const source=path.join(dir,'run-family.json')
const report=JSON.parse(fs.readFileSync(source,'utf8'),(_,v,c)=>typeof v==='number'&&!Number.isSafeInteger(v)?BigInt(c.source):v)
const fmt=x=>x.toLocaleString('en-US')
const block=1n
const hex=b=>createHash('sha256').update(b).digest('hex')
const lookupDigest='82cb58f4a5a4b43ed7f47a4c9f0237648e0ceafc7f4b65e9abddfc8624367f0f'
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:810}})
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const lists=await page.evaluate(()=>{
   const get=id=>document.getElementById(id)
   const out=[]
   for(const o of get('choice').options){
    get('choice').value=o.value
    get('choice').dispatchEvent(new Event('change'))
    const values=[]
    for(const b of get('lines').children){
     b.click()
     if(b.getAttribute('aria-pressed')!=='true')throw Error('selection')
     values.push([b.dataset.x,b.dataset.y,b.querySelector('.mark').textContent,
       Array.from(b.querySelectorAll('.word'),n=>n.title),Array.from(get('longValues').children,n=>n.lastChild.textContent),
       get('equation').textContent])
    }
    out.push([Number(o.value),get('binary').textContent,Number(get('depth').textContent),get('losses').textContent,values])
   }
   return out
  })
  assert.equal(lists.length,21)
  let compared=0
  for(const [a,bin,d,text,values] of lists){
   const [even,odd]=report.data.filter(z=>z.address===a)
   assert.equal(bin,a.toString(2))
   assert.equal(d,even.depth)
   assert.equal(d,odd.depth)
   assert.equal(odd.width,even.width)
   const m=block<<BigInt(d),q=block<<BigInt(even.width)
   assert.equal(values.length,Number(m/q))
   assert.equal(text,(even.transfer?'6':'4')+' of '+(d<=16?fmt(m):'2'+d))
   const seen=new Set()
   for(const [lo,hi,mode,title,exact,eq] of values){
    const x=BigInt(lo),y=BigInt(hi)
    assert(x<m&&y<m&&x>=0n&&y>=0n)
    assert.equal(x%q,BigInt(even.base))
    assert.equal(y%q,BigInt(odd.base))
    assert.equal((x+y)%m,BigInt(a-1))
    assert.equal(mode,even.transfer&&BigInt(even.transfer)===x?'Transfer':'Pair lost')
    assert.equal(mode,odd.transfer&&BigInt(odd.transfer)===y?'Transfer':'Pair lost')
    assert.deepEqual([fmt(x),fmt(y)],title)
    assert.deepEqual(exact,[even.base,odd.base,x,y,x+y,m].map(fmt))
    assert(eq.endsWith('leaves '+fmt(a-1)+'.'))
    seen.add(x);seen.add(y);compared++
   }
   assert.equal(seen.size,values.length*2)
  }
  const sample=await page.evaluate(()=>{
   const get=id=>document.getElementById(id)
   get('find').click()
   const set=k=>{get('value').value=k;get('value').dispatchEvent(new Event('input'))}
   for(const k of [1,-4,3.5,2050,'']){
    set(k)
    if(!get('reading').hidden||get('message').hidden)throw Error('range')
   }
   let result=''
   for(let k=2;k<=2049;++k){
    set(k)
    if(get('reading').hidden||!get('message').hidden)throw Error('display')
    result+=JSON.stringify([k,Number(get('power').textContent),Number(get('size').textContent),
        Number(get('candidate').textContent.replaceAll(',','')),get('outcome').dataset.state])+'\n'
    if(['transfer','loss'].includes(get('outcome').dataset.state)){
     get('see').click()
     const selected=document.querySelector('#lines button[aria-pressed="true"]')
     const m=1n<<BigInt(get('depth').textContent)
     if(![BigInt(selected.dataset.x),BigInt(selected.dataset.y)].includes(BigInt(k)%m))throw Error('pair '+k)
     get('find').click()
    }
   }
   return result
  })
  assert.equal(hex(sample),lookupDigest)
  const widths=[320,340,375,390,450,590,700,701,800,950,1152]
  for(const width of widths){
   await page.setViewportSize({width,height:830})
   const issues=await page.evaluate(()=>{
    const get=id=>document.getElementById(id)
    const issues=[]
    const check=h=>{
     for(const el of document.querySelectorAll('body,nav,button,main,section:not([hidden]),.numbers,.number,#meaning,#why,#enter,#equation,#longValues,.bar,details,footer,#interpret')){
      if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)issues.push([h,el.id||el.className||el.tagName,el.scrollWidth,el.clientWidth])
     }
    }
    for(const el of document.querySelectorAll('details'))el.open=true
    get('pairs').click()
    for(const btn of get('presets').children){btn.click();check(btn.textContent)}
    for(const o of get('choice').options){
     get('choice').value=o.value;get('choice').dispatchEvent(new Event('change'))
     get('full').open=true;check(o.value)
    }
    get('find').click()
    for(const btn of get('examples').children){btn.click();check(btn.textContent)}
    for(const el of document.querySelectorAll('details'))el.open=false
    return issues
   })
   assert.deepEqual(issues,[],width+'px '+JSON.stringify(issues.slice(0,4)))
   if(process.argv[2]&&[340,390,1152].includes(width)){
    if(width!==390){
     await page.locator('#pairs').click()
     await page.selectOption('#choice',width===340?'506':'10')
    }else await page.locator('#examples button[data-k="78"]').click()
    const shot=await page.screenshot({fullPage:true})
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+compared+' pairs at 21 addresses, 2048 lookups, all 132 entry links, 5 invalid entries and 11 widths, offline.')
  const files=[html,__filename,source,path.join(__dirname,'run_locator.py')]
  if(process.argv[2])for(const n of ['340.png','390.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hex(fs.readFileSync(f)))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
