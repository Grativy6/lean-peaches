'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'outer.html')
const sources=['outer-square.json','outer-replay.json'].map(n=>path.join(root,n))
const [first,second]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const record of [first,second])for(const [p,h] of Object.entries(record.sha256))
  assert.equal(sha(path.resolve(__dirname,'../..',p)),h)
const fmt=x=>x.toLocaleString('en-US')
const widths=[320,340,390,440,500,615,640,641,720,780,781,820,960,1152]
function rule(m){
  const p=31-Math.clz32(m),c=2**p,B=2n**BigInt(m-p)
  const passes=u=>m>=c+p&&((1n<<BigInt(c))*u<BigInt(c+1)*(B+u))
  // Binary search on the actual inequality, independent of the closed form.
  let lo=0n,hi=B
  while(hi-lo>1n){
    const mid=(hi+lo)/2n
    if(passes(mid))lo=mid
    else hi=mid
  }
  const n=(lo+1n)/2n,last=2n*n-1n
  const ok=u=>u%2n===1n&&passes(u)
  return {p,c,B,n,last,ok}
}
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const ranges=await page.evaluate(()=>{
    const out=[]
    for(let m=28;m<=1024;m++){
      const {p,c,B,count}=limits(m)
      out.push([p,c,B.toString(),count.toString()])
    }
    return out
  })
  for(const [i,item] of ranges.entries()){
    const {p,c,B,n}=rule(i+28)
    assert.deepEqual(item,[p,c,String(B),String(n)])
  }
  const cases=[28,30,31,32,36,37,63,64,91,127,128,191,254,255,256,511,512,1023,1024]
  const panels=await page.evaluate(cases=>{
    const answers=[]
    for(const m of cases){
      $('m').value=m;$('form').requestSubmit()
      for(const id of ['start','edge']){
        if($(id).disabled)continue
        $(id).click()
        const labels=Array.from($('slots').children,b=>{
          b.click()
          if(b.getAttribute('aria-pressed')!=='true')throw Error('selection')
          return [b.className,$('picked').textContent,b.textContent]
        })
        answers.push([m,id,$('first').textContent,$('next').textContent,labels])
      }
    }
    const old=$('first').textContent
    for(const bad of ['','-1','27','1025','1,024','4e2','45.0']){
      $('m').value=bad;$('form').requestSubmit()
      if($('m').getAttribute('aria-invalid')!=='true'||!$('alert').textContent||$('first').textContent!==old)
        throw Error('validation')
    }
    return answers
  },cases)
  let cells=0
  for(const [m,id,a,b,labels] of panels){
    const {p,c,B,n,last,ok}=rule(m)
    assert(a.startsWith('B = 2'+(m-p)))
    if(m-p<70)assert(a.endsWith(fmt(B)))
    if(n>=1000000000000n)assert(n<(1n<<BigInt(m+1-c)))
    assert.equal(b,n?(n<1000000000000n?fmt(n)+' left open':'Under 2'+(m+1-c)+' left open'):'All covered')
    for(const [i,[kind,pick,tag]] of labels.entries()){
      const relative=id==='edge'&&n>5n
      const u=relative?last-8n+BigInt(i):1n+BigInt(i)
      assert.equal(kind,ok(u)?'open':'full')
      assert.equal(tag,relative?(i>8?'+'+(i-8):String(i-8)):String(u))
      assert.equal(pick,'u = '+fmt(u)+' · '+(ok(u)?'Open under this test':'Both guaranteed full'))
      cells++
    }
  }
  await page.fill('#m','28');await page.press('#m','Enter')
  assert.equal(await page.getAttribute('#m','aria-invalid'),null)
  assert.equal(await page.textContent('#next'),'2,177 left open')
  const examples=await page.evaluate(()=>data.map((z,i)=>{
    $('trial').value=i+1;$('trial').dispatchEvent(new Event('input'))
    return [z,$('counter').textContent,$('story').textContent,$('earned').textContent,$('short').textContent]
  }))
  assert.equal(examples.length,64)
  for(const [idx,[v,head,story,paid,short]] of examples.entries()){
    assert.deepEqual(v,first.examples[idx])
    const [p,b,i,m,x,cost]=v,u=BigInt(x)
    const k=BigInt(b)+2n**BigInt(m)*(2n**BigInt(m-p)+u)
    const mult=BigInt(b===1?i+1:1),step=(u<<BigInt(m+i))
    assert.equal(step%mult,0n)
    const a=BigInt(i)+step/mult
    assert.equal(head,'Candidate '+(idx+1)+' of 64 · m = '+m+', b = '+b+', sample '+i+', u = '+fmt(u))
    assert.equal(story,'Allowance '+fmt(k)+' · address '+fmt(a))
    assert.equal(paid,cost+' of '+2*m+' required digits')
    assert.equal(short,2*m-cost+' short')
    assert(rule(m).ok(u))
  }
  assert(await page.isDisabled('#advance'))
  await page.click('#prev');assert.equal(await page.inputValue('#trial'),'63')
  await page.click('#advance');assert.equal(await page.inputValue('#trial'),'64')
  await page.click('#closest');assert.equal(await page.textContent('#short'),second.minimumShortfall+' short')
  for(const width of widths){
    await page.setViewportSize({width,height:810})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const m of [28,32,37,511,1023,1024]){
        view(m,true)
        for(const el of document.querySelectorAll('body,main,section,article,details,.group,.row,form,button,#slots,#picked,#status,#story,footer')){
          if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([m,el.id,el.tagName,el.className])
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        view(w===340?32:w===820?37:28,w===820);$('closest').click()
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'saved screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+ranges.length+' multiplier bounds, '+cells+' offset decisions, 7 invalid entries, 64 exact candidates, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,...sources,path.join(__dirname,'outer_square.py'),path.join(__dirname,'outer_replay.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
