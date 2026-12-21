// Local checks. Chrome runs offline. Audio is captured from the generated buffer.
const {chromium}=require('playwright')
const {pathToFileURL}=require('node:url')
const path=require('node:path')
const {readFileSync}=require('node:fs')
const assert=require('node:assert/strict')
const data=JSON.parse(readFileSync(path.join(__dirname,'timeline.json'),'utf8'))
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true,args:['--mute-audio']})
 try{
  const p=await browser.newPage({offline:true})
  const errors=[]
  p.on('pageerror',e=>errors.push(String(e)))
  p.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  p.setDefaultTimeout(4500)
  await p.goto(pathToFileURL(path.join(__dirname,'index.html')).href)
  assert.deepEqual(errors,[])
  const checked=await p.evaluate(rows=>{
    let trials=0
    for(const h of studied){
      const all=histories(h)
      const accepted=[]
      const row=rows.find(r=>r.h===h)
      if(forest(h)!==row.bad)throw Error('word count '+h)
      function repeated(hits){
       const w=Array.from({length:h},(_,i)=>hits.includes(i+1)?'1':'0').join('')
       return (w+w).slice(1,-1).includes(w)
      }
      if(!repeated(all[0])||all.slice(1).some(repeated))throw Error('wrong periodic input')
      for(let m=1;m<=h/block(h);m++)for(let k=0;k<=h;k++){
        trials++
        const obs=evaluate(all,[[k,m]])
        if(obs.same!==indistinguishable(h,k,m))throw Error('equivalence '+[h,k,m])
        if(obs.same!==(cutoff(h,m)!==null&&k>=cutoff(h,m)))throw Error('cutoff')
        if(obs.same)accepted.push([k,m])
      }
      if(accepted.length!==row.joined||!evaluate(all,accepted).same)throw Error('pool '+h)
    }
    return trials
  },data)
  console.log(checked,'camera settings matched the four-case swap and the pooled control.')
  const label=async id=>p.locator('#'+id).textContent()
  for(const width of [320,375,780,900,1120]){
   await p.setViewportSize({width,height:900})
   await p.click('#choices button[value="21"]')
   assert.equal(await label('at'),'14')
   assert.equal(await label('returned'),'Same recording')
   await p.click('#meet')
   await p.click('#less')
   assert.equal(await label('returned'),'The recordings differ')
   await p.click('#meet')
   assert.match(await label('panelAnswer'),/can tell/)
   await p.click('#clear')
   await p.click('#edge')
   await p.click('#extra')
   assert.equal(await label('returned'),'The recordings differ')
   await p.click('#end')
   assert.equal(await label('returned'),'Same recording')
   await p.click('#extra')
   assert.ok(await p.locator('#edge').isDisabled())
   await p.click('#choices button[value="49"]')
   assert.equal(await label('depth'),'5')
   assert.equal(await label('at'),'42')
   await p.focus('#start');await p.keyboard.press('ArrowLeft')
   assert.equal(await label('returned'),'The recordings differ')
   assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth))
   await p.click('#choices button[value="21"]')
   if(process.env.PREVIEW_DIR)await p.screenshot({path:path.join(process.env.PREVIEW_DIR,'movie-'+width+'.png'),fullPage:true})
  }
  for(const id of ['listen','late']){
   await p.click('#'+id)
   await p.waitForFunction(()=>!!current)
   const hits=await p.evaluate(()=>{
     const a=current.buffer.getChannelData(0),S=current.buffer.sampleRate
     const k=$('late').getAttribute('aria-pressed')==='true'?+$('start').value:0
     const seq=[]
     for(let s=0;s<2;s++){
       const row=[]
       for(let j=k+1;j<=h;j++){
         const lo=Math.floor((s*(.168*(h-k)+.49)+.168*(j-k-1))*S)
         const peak=Math.max(...a.subarray(lo,lo+Math.floor(.15*S)))
         if(peak>.18)row.push(j)
       }
       seq.push(row)
     }
     return seq
   })
   assert.deepEqual(hits,id==='listen'?[[7,14,21],[1,14,21]]:[[21],[21]])
   await p.click('#silence')
   assert.equal(await p.evaluate(()=>current),null)
  }
  assert.deepEqual(errors,[])
  console.log('Checked full and suffix drum buffers, keyboard, pooling, mobile and desktop widths, zero remote requests.')
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
