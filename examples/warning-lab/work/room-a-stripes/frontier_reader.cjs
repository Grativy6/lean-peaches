'use strict'
// Run offline. Supply an existing empty output directory to save screenshots.
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const pageFile=path.join(__dirname,'frontier.html')
const source=path.join(dir,'frontier-check.json')
const report=JSON.parse(fs.readFileSync(source),(_,x,c)=>typeof x==='number'&&!Number.isSafeInteger(x)?BigInt(c.source):x)
const ref=report.addresses.find(z=>z.a===10)
const widths=[320,340,365,366,390,450,580,675,676,750,820,900,901,1152]
const names={lost:'Lost',divided:'Separated',left:'Left',right:'Right'}
const indices={lost:'1, 1',divided:'2, 2',left:'3, 1',right:'1, 3'}
const fmt=x=>x.toLocaleString('en-US')
async function run(){
 const browser=await chromium.launch({headless:true,channel:'chrome'})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true})
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(pageFile).href)
  const data=await page.evaluate(()=>{
    const get=id=>document.getElementById(id)
    const rows=[]
    for(const id of ['even','odd']){
      get(id).click()
      for(let m=1;m<=38;m++){
        get('slider').value=m
        get('slider').dispatchEvent(new Event('input'))
        if(+get('step').textContent!==m||get('prev').disabled!==(m===1)||get('next').disabled!==(m===38))throw Error('step')
        const cells=[]
        if(id==='even'||m<=2)for(const button of document.querySelectorAll('.cell')){
          button.click()
          if(button.getAttribute('aria-pressed')!=='true')throw Error('selection')
          cells.push([button.dataset.k,button.dataset.a,button.querySelector('em').textContent,
             button.querySelector('strong').textContent,get('reading').textContent,
             get('explain').textContent.split('.')[0],!get('later').hidden])
        }
        rows.push([['loss','sep','wait'].map(k=>get(k).textContent),cells])
      }
    }
    get('prev').click()
    if(get('step').textContent!=='37')throw Error('prev')
    get('next').click()
    if(get('step').textContent!=='38')throw Error('next')
    get('revisit').click()
    if(get('later').hidden||get('step').textContent!=='6'||get('even').getAttribute('aria-pressed')!=='true')throw Error('return')
    return [rows,get('later').textContent]
  })
  assert.ok(data[1].includes(fmt(report.late.allowance)))
  let n=0,extra=0
  for(const [i,[totals,cells]] of data[0].entries()){
    const side=i<38?0:1,m=i%38+1,f=ref.detail[side]
    const j=Math.min(m,f.length),expected=f[j-1],scale=4n**BigInt(m-j)
    assert.deepEqual(totals,[fmt(BigInt(expected.lost)*scale),fmt(BigInt(expected.divided)*scale),fmt(expected.live.length)])
    if(m>j){assert.equal(cells.length,0);continue}
    assert.equal(cells.length,4*expected.rows.length)
    const step=1n<<BigInt(7+2*(m-1))
    for(const [b,[k,a,options]] of expected.rows.entries()){
      for(const [u,[[L,R],key]] of options.entries()){
        const e=BigInt(k)+BigInt(u)*step
        const special=m===6&&e===BigInt(report.late.allowance)%(4n*step)
        if(special)extra++
        assert.deepEqual(cells[4*b+u],[String(e),String(a),u.toString(2).padStart(2,'0'),names[key],
          'Allowance '+fmt(e)+' mod '+fmt(4n*step)+'  ·  '+names[key],
          'Readings ('+L+', '+R+') give child indices ('+indices[key]+')',special])
        n++
      }
    }
  }
  assert.equal(extra,1)
  for(const width of widths){
    await page.setViewportSize({width,height:820})
    const issues=await page.evaluate(()=>{
      const get=id=>document.getElementById(id),out=[]
      for(const el of document.querySelectorAll('details'))el.open=true
      for(const group of ['odd','even']){
        get(group).click()
        for(const m of [1,2,3,6,15,26,30,33,36,38]){
          get('slider').value=m;get('slider').dispatchEvent(new Event('input'))
          for(const el of document.querySelectorAll('body,main,nav,.stat,.line,.id,.cell,#pick,#summary,details,footer')){
            if(el.clientWidth&&el.scrollWidth>el.clientWidth+1)out.push([group,m,el.className||el.tagName])
          }
        }
      }
      for(const el of document.querySelectorAll('details'))el.open=false
      return out
    })
    assert.deepEqual(issues,[],width+'px overflow '+JSON.stringify(issues.slice(0,3)))
    if(process.argv[2]&&[340,820,1152].includes(width)){
      await page.evaluate(w=>{
        const get=id=>document.getElementById(id)
        if(w===340)get('end').click()
        if(w===820)get('revisit').click()
        if(w===1152){get('slider').value=3;get('slider').dispatchEvent(new Event('input'))}
        window.scrollTo(0,0)
      },width)
      fs.writeFileSync(path.join(process.argv[2],width+'.png'),await page.screenshot({fullPage:true}),{flag:'wx'})
    }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 76 split totals, '+n+' cell decisions, one depth-70 example, '+widths.length+' widths, offline.')
  const files=[pageFile,__filename,source,path.join(__dirname,'frontier_check.py')]
  if(process.argv[2])for(const n of ['340.png','820.png','1152.png'])files.push(path.join(process.argv[2],n))
  for(const f of files)console.log(path.basename(f),createHash('sha256').update(fs.readFileSync(f)).digest('hex'))
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
