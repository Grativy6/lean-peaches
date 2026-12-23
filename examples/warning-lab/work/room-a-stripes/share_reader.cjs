'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'share.html')
const source=path.join(root,'share-check.json'),audit=path.join(root,'share-prefix.json')
const ref=fs.readFileSync(source,'utf8')
const checked=JSON.parse(fs.readFileSync(audit))
assert.equal(checked.sha256['share-check.json'],sha(source))
assert.equal(checked.sha256['share_prefix.py'],sha(path.join(__dirname,'share_prefix.py')))
const words=Array.from(ref.matchAll(/\[(\d+),(\d+),(\d+),(\d+),"(14|27|runs|cells)"\]/g),
  ([_,x,e,a,d,g])=>[x,+e,a,+d,g])
assert.equal(words.length,1112)
const fmt=x=>x.toLocaleString('en-US'),P=2n**83n,M=598566371486443418719064n
const widths=[320,340,390,464,465,510,654,655,656,750,820,860,861,978,1152]
const ids=['small','record','wall','last','period']
const cases=[2049n,1082027908414798n,552315424560060320065565n,37033281149735442691022n,P]
const B=61890312227474923184n,D=10n**21n
const controls=[0n,1n,2n,14n,27n,29n,59n,78n,1012n,1745151667409802762299n,
  139773861964236043214n,5925529118242651567928270n,2n**149n,10n**100n-1n,...cases]
const buckets=Array(32).fill(0n)
for(const [x,e] of words)buckets[Number(BigInt(x)%32n)]+=P>>BigInt(e)
assert.equal(buckets.reduce((a,b)=>a+b),M)
const one=(k,x,e)=>k<=x?0n:1n+((k-x-1n)>>BigInt(e))
const count=k=>words.reduce((t,[x,e])=>t+one(k,BigInt(x),e),0n)

async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  assert.deepEqual(await page.evaluate(()=>raw),words)
  const tests=await page.evaluate(()=>{
    const fmt=r=>[String(r[0]),r[5],String(r[2]),r[3],r[4]]
    const matched=words.map(([x,m])=>[fmt(lookup(x)),fmt(lookup(x+113n*m))])
    const census=[]
    for(let k=2n;k<=2048n;k++){
      const r=lookup(k)
      if(r)census.push([Number(k),Number(r[2]),r[3]])
    }
    return [matched,census]
  })
  assert.deepEqual(tests[0],words.map(w=>[w,w]))
  const lost=fs.readFileSync(path.join(root,'losses.txt'),'utf8').trim().split(/\r?\n/).map(
    row=>row.split(/\s+/).slice(0,3).map(Number))
  assert.equal(lost.length,127);assert.deepEqual(tests[1],lost)
  const panels=await page.evaluate(values=>{
    const out=[]
    for(const s of values){
      $('x').value=s;$('form').requestSubmit()
      const t=[$('count').textContent,$('compare').textContent,$('next').textContent,$('detail').textContent,$('step').disabled]
      $('step').click()
      t.push($('count').textContent)
      out.push(t)
    }
    return out
  },controls.map(String))
  for(const [i,k] of controls.entries()){
    const [n,threshold,next,detail,disabled,later]=panels[i]
    const total=count(k),after=count(k+1n)
    assert.equal(n,fmt(total));assert.equal(disabled,k===10n**100n-1n)
    assert.equal(later,disabled?n:fmt(after))
    assert.equal(next,'This one adds '+String(after-total)+'.')
    if(k)assert.equal(threshold.startsWith('Above'),total*D>B*k)
    const match=words.find(([x,e])=>(k&((1n<<BigInt(e))-1n))===BigInt(x))
    if(match)assert(detail.includes(fmt(BigInt(match[2]))+', depth '+match[3]+'.'))
  }
  assert.equal(count(P),M)
  assert.equal(count(cases[3]),2292001333164988050393n)
  const [buttons,portions]=await page.evaluate(ids=>{
    const examples=ids.map(id=>{
      $(id).click()
      return [$('x').value,$('case').textContent]
    })
    const portions=Array.from($('chart').children,b=>{
      b.click()
      if(b.getAttribute('aria-pressed')!=='true')throw Error('selection')
      return $('portion').textContent
    })
    for(const n of ['-1','1.2','2e3','','4,500','0x10','8'.repeat(101)]){
      $('x').value=n;$('form').requestSubmit()
      if($('x').getAttribute('aria-invalid')!=='true'||!$('message').textContent)throw Error('validation')
    }
    return [examples,portions]
  },ids)
  assert.deepEqual(buttons.map(b=>b[0]),cases.map(String))
  assert(buttons[1][1].includes('99'));assert(buttons[2][1].includes('981,109,282'))
  assert(buttons.every(b=>b[1].length>24))
  assert.equal(portions.length,32)
  portions.forEach((s,i)=>assert(s.startsWith(fmt(buckets[i])+' of '+fmt(P/32n))))
  await page.fill('#x','78');await page.press('#x','Enter')
  assert.equal(await page.getAttribute('#x','aria-invalid'),null)
  assert.equal(await page.textContent('#count'),'4')
  for(const width of widths){
    await page.setViewportSize({width,height:820})
    const leaks=await page.evaluate(ids=>{
      const out=[]
      document.querySelector('details').open=true
      for(const id of [...ids,'big']){
        if(id==='big')show(10n**100n-1n);else $(id).click()
        for(const el of document.querySelectorAll('body,main,button,section,details,.group,#chart,footer,#ending,#summary div,#card div')){
          if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([id,el.id,el.tagName,el.className])
        }
      }
      document.querySelector('details').open=false
      return out
    },ids)
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        $(w===340?'record':w===820?'wall':'small').click()
        window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 1,112 words and lifts, 2,047 allowances, 32 endings, '+controls.length+' count panels, five examples, seven invalid inputs, '+widths.length+' widths, offline.')
  const files=[html,__filename,source,audit,path.join(__dirname,'share_check.py'),path.join(__dirname,'share_prefix.py'),path.join(root,'losses.txt')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
