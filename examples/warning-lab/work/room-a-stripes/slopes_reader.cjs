'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'fixed-order.json'),html=path.join(__dirname,'slopes.html')
const records=JSON.parse(fs.readFileSync(source))
for(const [f,h] of Object.entries(records.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,440,441,560,561,650,651,720,820,821,960,1152]
const fmt=x=>x.toLocaleString('en-US')
const pow=n=>2n**BigInt(n)
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const summary=await page.evaluate(async()=>{
    const all=[]
    for(const m of [28,31,32,91,127,128,511,512,1024,2048]){
      for(let d=2;d<=256;d++){
        for(const a of new Set([1,Math.floor(d/2)])){
          const rec=extent(m,a,d)
          const Q=pow(m),val=t=>2n*BigInt(m)*(BigInt(d)*t-BigInt(a)*Q)
          const first=rec.first,last=rec.last
          if(first<1n||first>last||last>Q/2n||val(first)<=-Q||val(last)>=Q||
              (first>1n&&val(first-1n)>-Q)||(last<Q/2n&&val(last+1n)<Q)||
              val(rec.middle)>0n||val(rec.middle+1n)<=0n)throw Error('strict endpoint')
          all.push([m,a,d,rec.first,rec.middle,rec.last].join(' ')+'\n')
        }
      }
    }
    const result=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(all.join('')))
    return [all.length,[...new Uint8Array(result)].map(x=>x.toString(16).padStart(2,'0')).join('')]
  })
  assert.deepEqual(summary,[records.windows,records.transcript])
  let checked=0
  const panels=await page.evaluate(rows=>{
    const out=[]
    for(const [w,num,den] of rows){
      show(w,num,den)
      const lines=[]
      for(const mark of document.querySelectorAll('[data-anchor]')){
        mark.click()
        for(const btn of $('steps').children){
          btn.click()
          if(btn.getAttribute('aria-pressed')!=='true')throw Error('inactive')
          lines.push([mark.dataset.anchor,Number(btn.textContent),btn.dataset.t,btn.className,
            $('info').className,$('exact').textContent,$('outcome').textContent,$('prior').textContent])
        }
      }
      out.push([$('leftEnd').textContent,$('cut').textContent,$('rightEnd').textContent,
        $('exactCount').textContent,$('known').textContent,$('ribbon').textContent,lines])
    }
    return out
  },records.panels)
  for(const [idx,[m,a,d,lo,mid,hi]] of records.panels.entries()){
    const [left,centre,right,qty,onset,bits,lines]=panels[idx],Q=pow(m)
    const ends={first:BigInt(lo),middle:BigInt(mid),last:BigInt(hi)}
    const dyadic=(d&(d-1))===0
    assert.deepEqual([left,centre,right],[lo,mid,hi])
    assert.equal(onset,d<=256?'From 28 zeros':'Onset unknown')
    assert.equal(qty,String((dyadic?ends.middle:ends.last)-ends.first+1n))
    assert.equal(bits,(BigInt(a)*pow(24)/BigInt(d)).toString(2).padStart(24,'0'))
    for(const [key,j,raw,style,info,display,answer,prior] of lines){
      const t=ends[key]+BigInt(j)
      assert.equal(raw,String(t));assert.equal(display,fmt(t))
      const delta=BigInt(d)*t-BigInt(a)*Q
      const legal=t>0n&&t<=Q/2n
      const close=2n*BigInt(m)*(delta<0n?-delta:delta)<Q
      const kind=legal&&close&&(!dyadic||delta<=0n)?(d<=256?'ok':'future'):'away'
      assert.equal(style,kind);assert.equal(info,kind)
      assert.equal(answer==='Both counts full',kind==='ok')
      assert.equal(prior.length>0,m<=511&&legal)
      checked++
    }
  }
  for(const [m,a,d] of [['27','1','3'],['2049','1','3'],['2e2','1','3'],['','1','3'],['28','0','3'],
                         ['28','1','0'],['28','2','3'],['28','1','65536'],['28','1.0','4']]){
    const old=await page.textContent('#exact')
    await page.fill('#m',m);await page.fill('#a',a);await page.fill('#d',d)
    await page.click('#form button')
    assert(await page.textContent('#alert'))
    assert.equal(await page.textContent('#exact'),old)
  }
  await page.fill('#a','2');await page.fill('#d','6');await page.press('#d','Enter')
  assert.equal(await page.textContent('#label'),'1 / 3')
  assert.equal(await page.textContent('#alert'),'')
  await page.click('#record');await page.click('#steps button:nth-child(7)')
  assert.equal(await page.textContent('#outcome'),'Right of a dyadic slope')
  await page.click('#wall')
  assert.equal(await page.textContent('#outcome'),'Eventual rule only')
  for(const screen of widths){
    await page.setViewportSize({width:screen,height:800})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(const m of [28,91,512,2048]){
        for(const [a,d] of [[1,2],[1,3],[1,4],[1,65535],[8192,65535],[32767,65535]]){
          show(m,a,d,'last')
          for(const el of document.querySelectorAll('body,main,header,section,article,form,.line,.group,button,#steps,#info,details,code,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([m,el.id,el.tagName])
          }
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],screen+'px '+JSON.stringify(leaks.slice(0,3)))
    if(process.argv[2]&&[340,820,1152].includes(screen)){
      await page.mouse.move(0,0)
      await page.evaluate(()=>document.fonts.ready)
      await page.evaluate(w=>{
        if(w===340)show(91,1,4)
        if(w===820)show(512,8192,65535)
        if(w===1152)show(91,1,3,'first')
        document.activeElement.blur();window.scrollTo(0,0)
      },screen)
      const out=path.join(process.argv[2],screen+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out)){
        const previous=fs.readFileSync(out)
        if(!previous.equals(shot)){
          // Chrome sometimes changes antialiasing at rounded control
          // corners between full-page captures. Keep all other pixels exact.
          const png=require('pngjs').PNG
          const a=png.sync.read(previous),b=png.sync.read(shot)
          assert.deepEqual([a.width,a.height],[b.width,b.height])
          const corners=await page.evaluate(()=>Array.from(
            document.querySelectorAll('#steps button,#ribbon span'),el=>{
              const r=el.getBoundingClientRect()
              return [r.left,r.top,r.right,r.bottom,parseFloat(getComputedStyle(el).borderTopLeftRadius)+1]
            }))
          for(let p=0;p<a.data.length;p++){
            const diff=Math.abs(a.data[p]-b.data[p])
            if(!diff)continue
            const x=(p>>2)%a.width+.5,y=Math.floor((p>>2)/a.width)+.5
            assert(diff<=5&&corners.some(([l,t,r,d,s])=>Math.min(Math.abs(x-l),Math.abs(x-r))<=s&&
              Math.min(Math.abs(y-t),Math.abs(y-d))<=s),'changed pixel at '+screen+' '+x+','+y+' by '+diff)
          }
        }
      }else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS '+summary[0]+' intervals, '+checked+' step decisions, 9 invalid entries, fraction reduction, '+widths.length+' screen sizes, offline.')
  const files=[html,__filename,source,path.join(__dirname,'fixed_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
