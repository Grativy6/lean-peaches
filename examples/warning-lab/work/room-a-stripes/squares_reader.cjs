'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'squares.html')
const sources=['band-check.json','band-verified.json','band-fraction.json'].map(n=>path.join(root,n))
const [first,second,third]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const report of [first,second,third])for(const [f,h] of Object.entries(report.sha256))
  assert.equal(sha(path.resolve(__dirname,'../..',f)),h)
const fmt=x=>x.toLocaleString('en-US')
const widths=[320,340,390,440,500,615,680,681,720,780,820,830,831,960,1152]
function checkBounds([m,p,q,old,second,limit]){
  const a=31-Math.clz32(m), c=1<<a, B=1n<<BigInt(m-a)
  let r=4
  while(2**r<2*a)r++
  // Binary search on the strict inequality underlying the earlier count.
  let lo=0n, hi=B
  while(hi-lo>1n){
    const mid=(hi+lo)/2n
    if(m>=c+a && mid*(1n<<BigInt(c))<BigInt(c+1)*(B+mid))lo=mid
    else hi=mid
  }
  const size=(lo+1n)/2n
  assert.deepEqual([p,q,old,second,limit],[a,r,String(size),Math.min(2*c,Number(size)),
    2*(2*c-2**r)*(2*c/2**r-1)])
  if(m>=32)assert(limit*a<=4*m*m)
}
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}), errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const checks=await page.evaluate(()=>{
    const cases=[]
    for(const btn of $('strip').children){
      btn.click()
      if(btn.getAttribute('aria-pressed')!=='true')throw Error('button')
      cases.push([+btn.dataset.case,$('offset').textContent,$('angle').textContent,
        $('tail').textContent,$('price').textContent,$('detail').textContent,$('finish').hidden,
        $('earned').textContent,$('short').textContent,document.querySelectorAll('.due').length])
    }
    return {cases,totals:Array.from(document.querySelectorAll('.flow strong'),s=>s.textContent),
            old:$('old').textContent,small:String(smallC),large:String(C)}
  })
  const totals=first.table.reduce((t,row)=>t.map((n,i)=>n+row[i+4]),[0,0,0,0,0])
  assert.deepEqual(checks.totals,totals.map(fmt))
  assert.deepEqual(totals,[second.tuples,second.soluble,second.small,second.addresses.length,0])
  assert.deepEqual([checks.small,checks.large],third.sample19)
  assert.equal(checks.old,'13 of 26 required bits')
  assert.equal(checks.cases.length,first.offsets.length)
  for(const [n,[m,u,angle,tail,price,detail,hidden,earned,short,count]] of checks.cases.entries()){
    assert.deepEqual([8,1,19,16,m,u],first.offsets[n])
    const x=BigInt(u)
    assert.equal(angle,'u mod 5 = '+x%5n)
    assert.equal(tail,fmt(x%4096n))
    assert.equal(price,third.orders[n]+' bits · need '+(m-12))
    const match=second.addresses.find(row=>row[4]===m)
    assert.equal(hidden,!match)
    if(!match){assert(x%5n>0n);continue}
    assert.equal(u,match[5]);assert.equal(x%5n,0n)
    assert.equal(detail,'Address a = '+(19n+(x<<BigInt(m+19))/20n))
    assert.equal(earned,fmt(match[6])+' of '+fmt(2*m)+' required')
    assert.equal(short,2*m-match[6]+' short')
    assert.equal(count,2*m-match[6])
  }
  const all=await page.evaluate(()=>{
    const out=[]
    for(let m=28;m<=1024;m++){
      const {p,q,old,second,limit}=bounds(m)
      $('m').value=m;$('form').requestSubmit()
      if($('count').textContent!=='At most '+fmt(second)||$('all').textContent!=='At most '+fmt(limit)
        || $('split').querySelector('sup').textContent!==String(m-p+1)
        || $('broad').querySelector('sup').textContent!==String(m-q+1)
        || $('depth').textContent.includes('zero failures')!==(m<=511))throw Error('display '+m)
      out.push([m,p,q,String(old),second,limit])
    }
    for(const bad of ['','-1','27','1025','1,024','4e2','45.0']){
      const old=$('depth').textContent
      $('m').value=bad;$('form').requestSubmit()
      if($('m').getAttribute('aria-invalid')!=='true'||!$('alert').textContent||$('depth').textContent!==old)
        throw Error('validation')
    }
    return out
  })
  all.forEach(checkBounds)
  await page.click('#record')
  assert.equal(await page.getAttribute('#m','aria-invalid'),null)
  assert.equal(await page.textContent('#before'),'Earlier bound · 68,157,440')
  assert.equal(await page.textContent('#count'),'At most 128')
  await page.fill('#m','28');await page.press('#m','Enter')
  assert.equal(await page.textContent('#before'),'Earlier bound · 2,177')
  for(const width of widths){
    await page.setViewportSize({width,height:810})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const [m,x] of [[28,316],[32,459],[91,485],[511,486],[512,487],[1023,485],[1024,316]]){
        pick(x);view(m)
        for(const e of document.querySelectorAll('body,main,section,article,details,.flow div,.group,.twins,form,button,#strip,.paper,#ticks,code,footer'))
          if(e.clientWidth&&e.scrollWidth>e.clientWidth+1)out.push([m,e.id,e.tagName,e.className])
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        view(w===340?511:w===820?512:91);pick(w===340?487:w===820?316:485)
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'saved screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+all.length+' bounds, 7 invalid entries, 2 coefficient checks, 13 offsets, 3 moments, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,...sources,...['band_check.py','band_verify.py','band_fraction.py'].map(f=>path.join(__dirname,f))]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
