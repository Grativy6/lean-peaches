'use strict'
// Compare browser output with independently recovered words, the full
// low grid and the recorded integer-product indices. Use an empty target
// directory if you want the screenshots as well.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'again.html'),source=path.join(dir,'returns-replay.json')
const report=JSON.parse(fs.readFileSync(source),(_,x,c)=>typeof x==='number'&&!Number.isSafeInteger(x)?BigInt(c.source):x)
const widths=[320,340,375,390,400,401,460,461,600,620,621,720,820,821,900,1152]
const fmt=n=>n.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({headless:true,channel:'chrome'})
 try{
  const page=await browser.newPage({offline:true})
  const errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const answers=await page.evaluate(()=>{
    const el=id=>document.getElementById(id)
    const input=x=>{el('allowance').value=x;el('allowance').dispatchEvent(new Event('input'));return el('answer').dataset.hit}
    const all=[]
    for(const id of ['even','odd']){
      el(id).click()
      const cells=[]
      for(const btn of el('choices').children){
        btn.click()
        if(btn.getAttribute('aria-pressed')!=='true')throw Error('stale highlight')
        const k=BigInt(el('allowance').value)
        const hit=el('answer').dataset.hit,why=el('why').textContent
        const higher=String(k+(731n<<77n))
        cells.push([String(k),btn.className,btn.textContent,hit,input(higher),input(k.toLocaleString('en-US')),why])
      }
      all.push({cells,first:el('start').textContent,last:el('finish').textContent,math:el('math').textContent})
    }
    const samples=[]
    for(const id of ['control','early','bit75','bit76']){
      el(id).click()
      samples.push(el('answer').dataset.hit)
    }
    for(const t of ['-1','4.5','1,23','1e10','10 14','']){
      input(t)
      if(!el('answer').classList.contains('bad'))throw Error('accepted '+t)
    }
    if(input('1'+'0'.repeat(3000)+String(187).padStart(80,'0'))!=='138/8')throw Error('long input')
    const grid=[]
    for(let i=0;i<262144;i++){
      const z=lookup(BigInt(i))
      if(z)grid.push([i,String(z[0]),z[1]])
    }
    return {all,samples,grid}
  })
  const want=[]
  for(const [x,e,a,d] of report.early)for(let i=x;i<262144;i+=2**e)want.push([i,String(a),d])
  assert.deepEqual(answers.grid,want.sort((a,b)=>a[0]-b[0]))
  assert.equal(answers.grid.length,report.earlyCount18)
  assert.deepEqual(answers.samples,['','138/8','138/70',(138n+(1n<<70n))+'/71'])
  for(const [i,data] of answers.all.entries()){
    const ref=report.sides[i]
    assert.equal(data.first,'Depth '+ref.separation)
    assert.equal(data.last,'Depth '+ref.depth)
    assert.equal(data.math,'('+ref.cost+(ref.beta<0?' + ':' − ')+Math.abs(ref.beta)+') ÷ 2')
    for(const [j,cell] of data.cells.entries()){
      const [k,mark,text,x,y,z,why]=cell
      const item=ref.choices[j],code=j.toString(2).padStart(3,'0')
      const name=item.mark==='divided'?'Separate':'Lose at '+(ref.depth+(item.mark==='next'?1:0))
      const addr=138n+(1n<<BigInt(ref.depth))
      const hit=item.mark==='divided'?'':item.mark==='next'?addr+'/'+(ref.depth+1):'138/'+ref.depth
      assert.deepEqual([k,mark,text,x,y,z],[String(item.k),item.mark,code+name,hit,hit,hit])
      if(mark!=='direct')assert.ok(why.includes(fmt(addr)))
      const [,l,r]=mark==='direct'?item.parent:item.child
      assert.ok(why.includes(l+' and '+r))
    }
    assert.equal(data.cells.length,8)
  }
  for(const width of widths){
    await page.setViewportSize({width,height:810})
    const issues=await page.evaluate(()=>{
      const leaks=[]
      for(const d of document.querySelectorAll('details'))d.open=true
      for(const id of ['odd','even']){
        document.getElementById(id).click()
        for(const btn of document.getElementById('choices').children){
          btn.click()
          for(const el of document.querySelectorAll('body,main,button,#stages,#stages div,#detail,#lookup,details,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)leaks.push([id,el.id||el.tagName,el.scrollWidth-el.clientWidth])
          }
        }
      }
      for(const d of document.querySelectorAll('details'))d.open=false
      return leaks
    })
    assert.deepEqual(issues,[],width+'px '+JSON.stringify(issues.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{document.getElementById(w===340?'bit76':w===820?'even':'odd').click();window.scrollTo(0,0)},width)
      fs.writeFileSync(path.join(process.argv[2],width+'.png'),await page.screenshot({fullPage:true}),{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 262144 low words, '+answers.grid.length+' positives, 16 late choices including high lifts and commas, four presets, six invalid inputs, one 3081-digit input, '+widths.length+' widths, offline.')
  const files=[html,__filename,source,path.join(__dirname,'returns_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),createHash('sha256').update(fs.readFileSync(f)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
