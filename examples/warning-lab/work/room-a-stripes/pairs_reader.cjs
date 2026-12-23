'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const sha=p=>require('node:crypto').createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'pairs.html'),file=path.join(root,'pair-charge.json')
const saved=JSON.parse(fs.readFileSync(file))
for(const [name,h] of Object.entries(saved.sha256))assert.equal(sha(path.resolve(root,'../..',name)),h)
const widths=[320,340,360,390,430,485,545,600,601,730,731,820,960,1152]
const fmt=x=>x.toLocaleString('en-US')
const view=(k,h,d)=>[fmt(k-h)+' of '+fmt(k)+' roots',d.length?d.map(([a,j])=>'Address '+fmt(a)+' · depth '+j).join(', '):'Every root present']
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  let checked=0,controls=0
  const kinds={more:0,less:0,moved:0,match:0}
  for(const base of saved.table){
    await page.selectOption('#base',String(base.b))
    const observed=await page.evaluate(()=>{
      const out=[]
      const card=id=>[$(id).querySelector('strong').textContent,$(id).querySelector('p').textContent]
      for(let m=1;m<=14;m++){
        $('width').value=String(m)
        $('width').dispatchEvent(new Event('change'))
        const shown=Array.from($('chart').children,(b,i)=>{
          b.click()
          if(b.getAttribute('aria-pressed')!=='true'||b.firstChild.textContent!==String(i+1))throw Error('position')
          return [card('old'),card('new'),b.className,$('equation').textContent,$('outside').textContent]
        })
        out.push([$('summary').textContent,shown])
      }
      return out
    })
    for(const [j,window] of base.windows.entries()){
      const m=j+1,n=window.filter(([_,h])=>h!==base.initial).length
      const [summary,shown]=observed[j]
      assert.equal(summary,'Deficit changes · '+n+' of '+window.length)
      assert.equal(shown.length,2**Math.floor(m/3))
      const control=saved.controls.find(([p,b])=>p===m&&b===base.b)
      if(control)controls++
      for(const [i,[t,h,d]] of window.entries()){
        const k=base.b+2**m*t
        const [a,b,kind,eq,more]=shown[i]
        assert.deepEqual(a,view(base.b,base.initial,base.drops))
        assert.deepEqual(b,view(k,h,d))
        assert.equal(eq,fmt(base.b)+' + 2'+m+' × '+fmt(t)+' = '+fmt(k))
        const code=h===base.initial?(JSON.stringify(d)===JSON.stringify(base.drops)?'match':'moved'):h>base.initial?'more':'less'
        assert.equal(kind,code)
        kinds[code]++
        if(control){
          const [,,z,x,a,l]=control
          assert.equal(BigInt(z),BigInt(base.b)+BigInt(x)*2n**BigInt(m))
          assert(more.includes('Multiplier '+fmt(BigInt(x)))&&more.includes('allowance '+fmt(BigInt(z)))&&more.includes('address '+fmt(a)+', depth '+l+'.'))
        }else assert.equal(more,'')
        checked++
      }
    }
  }
  assert.equal(checked,920);assert.equal(controls,12)
  for(const [id,b,m,t] of [['record',14,6,1],['cycle',78,12,3],['more',6094,14,1],['wall',1,5,1]]){
    await page.click('#'+id)
    assert.equal(await page.inputValue('#base'),String(b));assert.equal(await page.inputValue('#width'),String(m))
    assert.equal(await page.textContent('#chart button[aria-pressed="true"] b'),String(t))
  }
  for(const width of widths){
    await page.setViewportSize({width,height:840})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const id of ['wall','record','cycle','more','wide']){
        if(id==='wide')show(0,6,1);else $(id).click()
        for(const b of $('chart').children){
          b.click()
          for(const el of document.querySelectorAll('body,main,section,details,.group,article,nav,.row,#chart,button,#outside,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([id,el.id,el.tagName,el.className])
          }
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        $(w===340?'wall':w===820?'record':'cycle').click()
        document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+checked+' paired panels '+JSON.stringify(kinds)+', 12 outside controls, 4 presets, '+widths.length+' widths, offline.')
  const files=[html,__filename,file,path.join(__dirname,'pair_charge.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),sha(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
