'use strict'
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const hash=f=>require('node:crypto').createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=path.resolve(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const source=path.join(root,'fourth-check.json'),html=path.join(__dirname,'fourth.html')
const data=JSON.parse(fs.readFileSync(source)),c=data.constants
for(const [f,h] of Object.entries(data.sha256))assert.equal(hash(path.resolve(__dirname,'../..',f)),h)
const widths=[320,340,390,400,401,500,600,640,690,691,740,820,960,1152]
const fmt=n=>n.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const page=await browser.newPage({offline:true}),errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  const small=await page.evaluate(()=>constants())
  assert.deepEqual(small,[c.inverseAverage,c.scaledSlope,c.correction,c.offsetSquared,c.quartic,c.residues.at(-1),c.bound])
  assert.equal(await page.inputValue('#bits'),'15')
  assert.equal(await page.textContent('#first'),'21,583')
  await page.click('#next')
  assert.equal(await page.textContent('#remaining'),'The smallest positive choice exceeds the limit by 8,240.')
  await page.click('#prev')
  assert.equal(await page.inputValue('#bits'),'15')
  const rows=await page.evaluate(()=>{
    const answer=[]
    for(let i=1;i<=16;i++){
      $('bits').value=i;$('bits').dispatchEvent(new Event('input'))
      answer.push([$('count').textContent,$('residue').textContent,$('modulus').textContent,
        $('digits').textContent,document.querySelectorAll('.fresh').length,
        $('first').textContent,$('prev').disabled,$('next').disabled,$('result').className,
        Array.from($('marks').children,x=>[x.className,x.style.left])])
    }
    return answer
  })
  let ticks=0
  for(const [ix,[count,r,h,bits,fresh,values,prev,next,stage,marks]] of rows.entries()){
    const n=ix+1,step=2**n,target=54351%step
    const passing=[]
    for(let k=1;k<=46111;k++)if((k-54351)%step===0)passing.push(k)
    assert.equal(count,fmt(passing.length));assert.equal(passing.length,c.counts[ix])
    assert.equal(h,fmt(step));assert.equal(r,fmt(c.residues[ix]))
    assert.equal(bits,'·'.repeat(16-n)+target.toString(2).padStart(n,'0'));assert.equal(fresh,1)
    assert.equal(values,passing.length<=8?passing.map(fmt).join('   ·   '):'')
    assert.equal(prev,n===1);assert.equal(next,n===16);assert.equal(stage,passing.length?'open':'done')
    const by=Math.max(512,step)
    assert.equal(marks.length,65536/by)
    for(const [j,[kind,where]] of marks.entries()){
      const val=target+by*j
      assert.equal(kind.startsWith('inside'),val<=46111)
      assert(Math.abs(parseFloat(where)-val/65536*100)<.0001)
      ticks++
    }
  }
  for(const width of widths){
    await page.setViewportSize({width,height:810})
    const leaks=await page.evaluate(()=>{
      const out=[]
      document.querySelector('details').open=true
      for(let n=1;n<=16;n++){
        draw(n)
        for(const el of document.querySelectorAll('body,main,section,article,button,#controls,#digits,#first,details,footer')){
          if(el.scrollWidth>el.clientWidth+1)out.push([n,el.id,el.tagName])
        }
      }
      document.querySelector('details').open=false
      return out
    })
    assert.deepEqual(leaks,[],width+'px '+JSON.stringify(leaks.slice(0,2)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        draw(w===820?16:15);document.activeElement.blur();window.scrollTo(0,0)
      },width)
      const out=path.join(process.argv[2],width+'.png'),shot=await page.screenshot({fullPage:true})
      if(fs.existsSync(out))assert(fs.readFileSync(out).equals(shot),'screenshot changed '+width)
      else fs.writeFileSync(out,shot,{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS all 46,111 integers at 16 precisions, '+ticks+' tick locations, seven derived constants, '+widths.length+' screen widths, offline.')
  const files=[html,__filename,source,path.join(__dirname,'fourth_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),hash(f))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
