'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const sources=['routes-check.json','half-search.json'].map(f=>path.join(root,f))
const [control,old]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const [f,h] of Object.entries(control.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const html=path.join(__dirname,'lights.html'),widths=[320,340,390,440,520,610,611,720,820,930,931,960,1024,1152]
const pow=n=>1n<<BigInt(n)
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const check=await page.evaluate(()=>{
    const groups=[]
    for(const w of [91,128]){
      const count=w<128?7:17
      let hits=0,cost=0,worst=0
      for(let code=0;code<2**count;code++){
        const bits=code.toString(2).padStart(count,'0')
        const parts=[bits.slice(0,7)]
        if(count>7)parts.push(bits.slice(7))
        const n=fromMarks(w,Array.from(bits,(z,j)=>z==='1'?(j<7?j+7:j+105):0).filter(Boolean))
        const state=decide(read(w,n))
        if(parts.some((v,i)=>v!==read(w,n)[i]))throw Error('positions')
        const positive=parts.every(s=>parseInt(s,2)!==0)
        if(positive!==state.pass)throw Error('answer')
        let visited=0
        for(const piece of parts){
          visited+=piece.includes('1')?piece.split('1')[0].length+1:piece.length
          if(!piece.includes('1'))break
        }
        if(visited!==state.reads)throw Error('read count')
        hits+=state.pass?1:0;cost+=visited;worst=Math.max(worst,visited)
      }
      groups.push([count,hits,cost,worst])
    }
    for(let w=28;w<=2048;w++){
      const a=w<128?[[7,13]]:[[7,13],[112,121]]
      if(JSON.stringify(a)!==JSON.stringify(blocks(w)))throw Error('windows')
      for(const t of [1n,pow(w-1),pow(w-1)-1n,fromMarks(w,[9,116])]){
        const digits=t.toString(2).padStart(w,'0')
        const slices=a.map(([l,r])=>digits.slice(l-1,r))
        if(slices.join('|')!==read(w,t).join('|'))throw Error('index')
      }
    }
    return groups
  })
  assert.deepEqual(check,[[7,127,254,7],[17,129921,519938,17]])
  const amounts=await page.evaluate(rows=>{
    const hits=[0,0]
    for(const [w,b,i,k,u] of rows){
      if(i<8)continue
      const t=BigInt(k)*pow(w-Math.floor(Math.log2(i)))+BigInt(u)
      if(decide(read(w,t)).pass)hits[b]++
    }
    return hits
  },old.addresses)
  assert.equal(await page.textContent('#cost'),'8 checks if read left to right')
  await page.click('[data-pos="9"]')
  assert((await page.textContent('#promise')).includes('12 and 116'))
  await page.click('#wall')
  assert.equal(await page.textContent('#answer'),'Another check is needed')
  await page.click('#far')
  assert.equal(await page.textContent('#cost'),'17 checks if read left to right')
  await page.click('#record')
  assert.equal(await page.textContent('#cases'),'127 of 128 readings')
  await page.locator('#inputBox summary').click()
  for(const w of [28,91,127,128,512,1653,2048]){
    for(const positions of [[],[7],[13,121],[9,11,117,119]]){
      let n=positions.reduce((r,j)=>j<=w?r|pow(w-j):r,0n)
      if(n===0n)n=pow(w-1)
      await page.fill('#width',String(w));await page.fill('#value',String(n))
      await page.click('#custom button')
      const pass=positions.length>0&&(w<128||positions.some(j=>j>=112))
      assert.equal(await page.getAttribute('#result','class'),pass?'full':'open')
      assert.equal(await page.inputValue('#value'),String(n))
      if(pass)assert.equal(await page.textContent('#promise sup'),String(w-(w<128?2:3)))
    }
  }
  for(const [w,n] of [['27','1'],['2049','1'],['','1'],['1e3','1'],['128','0'],['128','-1'],['128',''],['128','3.1'],['128',String(pow(127)+1n)]]){
    const prev=await page.textContent('#promise')
    await page.fill('#width',w);await page.fill('#value',n);await page.click('#custom button')
    assert(await page.textContent('#alert'));assert.equal(await page.textContent('#promise'),prev)
  }
  await page.click('#reset');assert.equal(await page.textContent('#alert'),'')
  for(const screen of widths){
    await page.setViewportSize({width:screen,height:800})
    const leaks=await page.evaluate(()=>{
      const out=[]
      $('inputBox').open=true
      for(const w of [28,91,127,128,1653,2048]){
        for(const t of [1n,pow(w-1),fromMarks(w,[7,112]),fromMarks(w,[13,121])]){
          show(w,t)
          for(const el of document.querySelectorAll('body,main,section,article,form,button,.bits,.bits small,.group,details,#answer,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([w,el.id,el.tagName])
          }
        }
      }
      $('inputBox').open=false
      return out
    })
    assert.deepEqual(leaks,[],screen+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(screen)){
      await page.evaluate(w=>{
        demo(w===340?91:w===820?1653:128)
        if(w===820)$('wall').click()
        document.activeElement.blur();window.scrollTo(0,0)
      },screen)
      const out=path.join(process.argv[2],screen+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+screen)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 131,200 word patterns, 2,021 widths, 28 custom inputs, 9 invalid inputs, '+widths.length+' screen sizes, offline.')
  console.log('Reads across all words '+check[0][2]+' and '+check[1][2]+'. Earlier addresses now certified '+amounts[0]+' and '+amounts[1]+'.')
  const files=[html,__filename,...sources,path.join(__dirname,'routes_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
