'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const sources=['mask-check.json','even-check.json'].map(f=>path.join(root,f))
const [data,control]=sources.map(f=>JSON.parse(fs.readFileSync(f)))
for(const r of [data,control])for(const [f,h] of Object.entries(r.sha256))
  assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const html=path.join(__dirname,'mask.html')
const widths=[320,340,390,450,451,550,610,611,720,790,791,820,960,1030,1031,1152]
const fmt=x=>x.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const checks=await page.evaluate(async grid=>{
    const ok=(x,msg)=>{if(!x)throw Error(msg)}
    const lines=[]
    let pairs=0
    for(let m=28;m<=2048;m++){
      const {H,p}=terms(m),row=grid[p-4]
      ok(p===m.toString(2).length-1&&H===row[1]&&coverage(p)===row[2],'coverage')
      for(let r=2;r<=H+1;r++){
        const j=r===H+1?m:r
        const [a,b]=makePair(m,j)
        ok(0n<a&&0n<b&&a<=pow(m-1)&&b<=pow(m-1)&&(a^b)===pow(m-j),'positions')
        for(const n of [a,b]){
          const binary=n.toString(2).padStart(m,'0')
          const word=binary.slice(1,H)+binary.at(-1)
          ok(digits(m,n)===word,'encoding')
          ok(inspect(p,word).open===(n===a),'verdict')
          lines.push(m+' '+j+' '+word+'\n')
        }
        pairs++
      }
    }
    const digest=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(lines.join('')))
    return [pairs,Array.from(new Uint8Array(digest),n=>n.toString(16).padStart(2,'0')).join('')]
  },data.grid)
  assert.deepEqual(checks,[data.pairs,data.transcript])
  for(const [m,j,x,y] of data.examples){
    await page.click('[data-position="'+j+'"]')
    assert.equal(await page.textContent('#A'),x)
    assert.equal(await page.textContent('#B'),y)
    assert.equal(await page.textContent('#j'),'Only digit '+fmt(j)+' changes')
  }
  await page.click('#tail')
  assert((await page.textContent('#why')).includes('even'))
  await page.click('#last')
  assert.equal(await page.textContent('#j'),'Only digit 18 changes')
  for(const raw of ['','27','1,653','2049','-1','1e2','42.0']){
    await page.fill('#m',raw);await page.press('#m','Enter')
    assert.equal(await page.getAttribute('#m','aria-invalid'),'true')
    assert.equal(await page.textContent('#j'),'Only digit 18 changes')
  }
  await page.click('#wall')
  assert.equal(await page.getAttribute('#m','aria-invalid'),null)
  assert((await page.textContent('#full')).includes('beyond'))
  let displayed=0
  for(const screen of widths){
    await page.setViewportSize({width:screen,height:810})
    const [leaks,shown]=await page.evaluate(()=>{
      let seen=0
      const out=[]
      for(const d of document.querySelectorAll('details'))d.open=true
      for(const m of [28,32,91,128,316,512,1045,2048]){
        setPair(m,3)
        const {H}=terms(m)
        if($('grid').children.length!==H)throw Error('button count')
        for(const j of [3,5,H,m]){
          $('grid').querySelector('[data-position="'+j+'"]').click()
          const active=$('grid').querySelector('[aria-pressed="true"]')
          if(+active.dataset.position!==j)throw Error('selection')
          const [x,y]=makePair(m,j)
          const rows=Array.from($('grid').children,b=>Array.from(b.querySelectorAll('span'),e=>e.textContent))
          if(rows.map(r=>r[0]).join('')!==digits(m,x)||rows.map(r=>r[1]).join('')!==digits(m,y))throw Error('rows')
          for(const el of document.querySelectorAll('body,main,header,section,article,form,.line,.group,button,#grid,#grid small,#grid span,details,code,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([m,j,el.id,el.tagName])
          }
          seen++
        }
      }
      for(const d of document.querySelectorAll('details'))d.open=false
      return [out,seen]
    })
    assert.deepEqual(leaks,[],screen+'px '+JSON.stringify(leaks.slice(0,2)));displayed+=shown
    if(process.argv[2]&&[340,820,1152].includes(screen)){
      await page.evaluate(w=>{
        if(w===1152)setPair(91,12)
        else if(w===820)setPair(1045,1045)
        else setPair(28,3)
        document.activeElement.blur();window.scrollTo(0,0)
      },screen)
      const out=path.join(process.argv[2],screen+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+screen)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+checks[0]+' one-digit pairs, 2,021 widths, '+displayed+' displayed cases, 7 invalid entries, '+widths.length+' screen sizes, offline.')
  const files=[html,__filename,...sources,path.join(__dirname,'mask_check.py'),path.join(__dirname,'even_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
