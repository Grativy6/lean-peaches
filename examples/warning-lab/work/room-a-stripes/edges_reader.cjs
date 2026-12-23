'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const sources=['half-search.json','half-seven.json'].map(f=>path.join(root,f))
const [sweep,examples]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
const html=path.join(__dirname,'edges.html'),widths=[320,340,390,425,450,451,500,560,640,660,661,720,820,960,1152]
const pow=j=>2n**BigInt(j)
const test=[]
for(const record of sweep.addresses){
  const [m,b,i,w,u]=record,s=i.toString(2).length-1
  test.push([m,String(BigInt(w)*pow(m-s)+BigInt(u)),s])
}
for(const {m,multiplier} of examples.rows)test.push([m,multiplier,2])
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const points=await page.evaluate(test=>{
    const ensure=(ok,msg)=>{if(!ok)throw Error(msg)}
    let points=0
    for(let m=28;m<=2048;m++){
      const p=m.toString(2).length-1, c=2**p
      const end=2n**BigInt(m-1),B=end/BigInt(c/2)
      const safe=end-B+B/(2n**BigInt(c-2*p))
      const limit=Array.from({length:p-1},(_,k)=>2*2**(k+2)*(2**(k+1)-1)).reduce((x,y)=>x+y,0)
      for(const t of [1n,B,3n*B+2n,4n*B+2n,safe-1n,safe,safe+1n,end-1n,end]){
        const data=inspect(m,t)
        ensure(data.limit===limit&&data.first===safe&&data.rows.length===p-1,'bound '+m)
        const binary=t.toString(2).padStart(m,'0'),r=binary.length-binary.lastIndexOf('1')-1
        ensure(r===data.r,'low bits')
        for(const {s,w,u,reason} of data.rows){
          const block=binary.slice(0,s),suffix=binary.slice(s)
          ensure(BigInt('0b'+block)===w&&BigInt('0b'+suffix)===u,'binary split')
          const ok=block.includes('1')&&suffix.includes('1')&&suffix[0]==='0'&&
            !suffix.slice(0,2**s-2*s).includes('1')&&s>=2*r+2&&block.endsWith('0'.repeat(2*r))
          ensure(ok===(reason==='Open'),'criterion '+m+' '+s)
          if(t>=safe||r>=Math.floor(p/2))ensure(!ok,'safety')
        }
        points++
      }
    }
    for(const [m,t,s] of test){
      const row=inspect(m,BigInt(t)).rows.find(o=>o.s===s)
      ensure(row.reason==='Open','dropped a necessary candidate at '+m)
    }
    for(const [m,t] of [['27','1'],['2049','1'],['','1'],['28',''],['28','0'],['28','-1'],['28','1e3'],['28','134217729']]){
      const old=$('result').textContent
      $('m').value=m;$('t').value=t;$('form').requestSubmit()
      ensure($('alert').textContent&&$('result').textContent===old,'validation')
    }
    return points
  },test)
  await page.click('#record')
  assert.equal(await page.textContent('#result'),'Both allowances keep all their roots')
  await page.click('#wall')
  assert.equal(await page.textContent('#result'),'Digit test inconclusive')
  await page.click('#safe');await page.click('#less')
  assert.equal(await page.textContent('#result'),'Digit test inconclusive')
  await page.click('#more')
  assert.equal(await page.textContent('#result'),'Both allowances keep all their roots')
  await page.click('#far')
  assert.equal(await page.inputValue('#m'),'91')
  await page.fill('#m','1045');await page.fill('#t',examples.rows.at(-1).multiplier)
  await page.press('#t','Enter')
  assert.equal(await page.textContent('#result'),'Digit test inconclusive')
  assert((await page.textContent('#other')).includes('beyond'))
  for(const width of widths){
    await page.setViewportSize({width,height:800})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const m of [28,91,511,512,1045,2048]){
        const {first,top,B}=inspect(m,1n)
        for(const t of [first,first-1n,top,4n*B+2n]){
          display(m,t)
          for(const el of document.querySelectorAll('body,main,section,form,.line,.group,article,button,table,details,footer')){
            if(el.scrollWidth>el.clientWidth+1)out.push([m,el.id,el.tagName])
          }
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        display(28,3n*pow(24)+2n)
        if(w===340)$('wall').click()
        if(w===820){$('far').click();$('safe').click()}
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+points+' position tests at 2,021 widths, '+test.length+' address controls, 8 invalid inputs, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,...sources]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
