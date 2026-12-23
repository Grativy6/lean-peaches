'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'timing.html')
const source=path.join(root,'stream.json'),audit=path.join(root,'stream-verified.json')
const ref=JSON.parse(fs.readFileSync(source))
const widths=[320,340,390,391,418,540,650,651,750,820,850,851,980,1152]
const fmt=n=>n.toLocaleString('en-US')
function canonical(g){
  const bits=BigInt('0x'+g.streamHex),rows=[]
  const role=g.a===138?['Both','Neither']:['Odd','Even']
  for(let n=g.start;n<=g.through;n++){
    const b=bits>>BigInt(n)
    const T=n<64?g.shift14:g.shift32
    const payment=b+BigInt(T)
    const wait=(payment&-payment).toString(2).length
    const E=n+wait
    const fee=E-g.start+({138:4,394:0,650:5}[g.a])
    rows.push([n,wait,E,fee,2*E-4-fee,role[fee%2]])
  }
  return rows
}
async function run(){
  const verified=JSON.parse(fs.readFileSync(audit))
  assert.equal(verified.sha256['stream.json'],sha(source))
  assert.equal(verified.sha256['stream_verify.cjs'],sha(path.join(__dirname,'stream_verify.cjs')))
  const browser=await chromium.launch({channel:'chrome',headless:true})
  try{
    const page=await browser.newPage({offline:true})
    const errors=[]
    page.on('pageerror',e=>errors.push(String(e)))
    page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
    await page.goto(pathToFileURL(html).href)
    let checked=0,details=0
    for(const g of ref.tables){
      const rows=canonical(g)
      const read=await page.evaluate(([a,J,last])=>{
        const out=[]
        for(let n=J;n<=last;n++){
          const v=entry(a,n)
          out.push([v.n,v.wait,v.E,v.borrow,v.zeros,v.role])
        }
        return out
      },[g.a,g.start,g.through])
      assert.deepEqual(read,rows)
      checked+=rows.length
      const selected=[g.start,63,64,101,149,166,210,211,215,255,32768,...g.long.map(([n])=>n)]
      const shown=await page.evaluate(([a,sample])=>{
        const get=id=>document.getElementById(id),out=[]
        document.querySelector('[data-a="'+a+'"]').click()
        for(const m of sample){
          const start=Math.min(m,32763)
          get('length').value=start;get('go').click()
          const selected=get('six').children[m-start]
          selected.click()
          if(selected.getAttribute('aria-pressed')!=='true')throw Error('selection')
          out.push([[get('end').textContent,get('borrow').textContent,get('zeros').textContent],
            selected.querySelector('.role').textContent,
            Array.from(get('bits').children,r=>Array.from(r.querySelectorAll('span'),s=>[s.textContent,s.className]))])
        }
        return out
      },[g.a,selected])
      for(const [j,[nums,role,cells]] of shown.entries()){
        const n=selected[j],row=rows[n-g.start]
        assert.deepEqual(nums,row.slice(2,5).map(fmt))
        assert.equal(role,row[5])
        const len=n<64?14:32
        const x=BigInt('0x'+g.streamHex)>>BigInt(n),target=-BigInt(n<64?g.shift14:g.shift32)
        const size=Math.min(len,Math.max(8,row[1]+1))
        for(let r=0;r<3;r++){
          assert.equal(cells[r].length,size)
          for(let i=0;i<size;i++){
            const val=r?String(((r===1?x:target)>>BigInt(i))&1n):String(i+1)
            assert.deepEqual(cells[r][i],[val,i+1<row[1]?'on':i+1===row[1]?'off':'faint'])
          }
        }
        details++
      }
    }
    const presets=await page.evaluate(()=>{
      const get=id=>document.getElementById(id)
      const out=[]
      for(const id of ['five','record','wall','compare']){
        get(id).click()
        out.push([get('length').value,Array.from(get('six').children,b=>b.querySelector('.role').textContent)])
      }
      get('minus').click()
      if(+get('length').value!==148)throw Error('minus')
      get('plus').click()
      if(+get('length').value!==149)throw Error('plus')
      for(const n of ['','-1','40','32764','100000','7.2','2e2']){
        get('length').value=n;get('go').click()
        if(get('length').getAttribute('aria-invalid')!=='true'||!get('message').textContent)throw Error('validation')
      }
      return out
    })
    assert.deepEqual(presets[0],['210',['Even','Even','Even','Even','Even','Odd']])
    assert.equal(presets[1][0],'18759')
    assert.equal(presets[2][0],'166')
    assert.equal(new Set(presets[3][1]).size,1)
    await page.fill('#length','166')
    await page.press('#length','Enter')
    assert.equal(await page.getAttribute('#length','aria-invalid'),null)
    for(const width of widths){
      await page.setViewportSize({width,height:820})
      const leaks=await page.evaluate(()=>{
        const out=[]
        for(const d of document.querySelectorAll('details'))d.open=true
        for(const id of ['wall','record','compare','five']){
          document.getElementById(id).click()
          for(const btn of document.querySelectorAll('.pick')){
            btn.click()
            for(const el of document.querySelectorAll('body,main,button,details,.rail,.stat,.bar,footer,nav,#strip')){
              if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([id,el.tagName,el.className])
            }
          }
        }
        for(const d of document.querySelectorAll('details'))d.open=false
        return out
      })
      assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
      if(process.argv[2]&&[340,820,1152].includes(width)){
        await page.evaluate(w=>{
          document.getElementById(w===340?'record':w===820?'wall':'five').click();window.scrollTo(0,0)
        },width)
        const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
        if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'saved screenshot changed '+width)
        else fs.writeFileSync(out,shot,{flag:'wx'})
      }
    }
    assert.deepEqual(errors,[])
    assert.equal(checked,98179)
    console.log('PASS '+checked+' results, '+details+' digit panels, four presets, seven invalid inputs, '+widths.length+' widths, offline.')
    const files=[html,__filename,source,audit,path.join(__dirname,'stream_check.py'),path.join(__dirname,'stream_verify.cjs')]
    if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
    for(const f of files)console.log(path.basename(f),sha(f))
  }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
