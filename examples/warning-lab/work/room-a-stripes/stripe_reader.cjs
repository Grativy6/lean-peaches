'use strict'
// Read an exact class table from disk and exercise the standalone reader offline.
const fs=require('node:fs')
const path=require('node:path')
const assert=require('node:assert/strict')
const {pathToFileURL}=require('node:url')
const {chromium}=require('playwright')
const {createHash}=require('node:crypto')
const dir=path.join(__dirname,'../../receipt-archives/2026-12-22-room-a-stripes')
const html=path.join(__dirname,'stripes.html')
const source=path.join(dir,'frequency-verified/frequency.json')
const table=JSON.parse(fs.readFileSync(source,'utf8'),(_,v,ctx)=>
 typeof v==='number'&&!Number.isSafeInteger(v)?BigInt(ctx.source):v)
const rows=table.losses.map(([b,e,a,d])=>[BigInt(b),e,d])
const denom=1n<<128n
function reduce(x,y){
 while(!(x%2n)&&!(y%2n)){x/=2n;y/=2n}
 return y===1n?String(x):x+' / '+y
}
function expectShare(x,y,n){
 if(!x)return '0%'
 if(x===y)return '100%'
 const rounded=(x*200n*10n**BigInt(n)/y+1n)/2n
 if(!rounded)return '<0.'+'0'.repeat(n-1)+'1%'
 if(rounded===100n*10n**BigInt(n))return '>99.'+'9'.repeat(n)+'%'
 const s=String(rounded).padStart(n+1,'0')
 return s.slice(0,-n)+'.'+s.slice(-n)+'%'
}
function calculate(d){
 const a=Array(128).fill(0n)
 const active=rows.filter(z=>z[2]<=d)
 const width=Math.max(...active.map(z=>z[1]))
 // Directly count the union via pairwise containment. Exactly one pair
 // overlaps in the master table, and there is no triple intersection.
 let overlaps=0
 for(let i=0;i<active.length;++i){
  const [b,e]=active[i]
  const nested=active.some(([v,j],idx)=>idx!==i&&j<=e&&b%(1n<<BigInt(j))===v)
  if(nested){overlaps++;continue}
  for(let z=0n;z<128n;++z){
   const M=1n<<BigInt(Math.min(e,7))
   if((z-b)%M===0n)a[z]+=1n<<BigInt(135-Math.max(7,e))
  }
 }
 assert.equal(overlaps,Number(d>=54))
 assert(width<=135)
 return a
}
async function run(){
 const browser=await chromium.launch({channel:'chrome',headless:true})
 try{
  const errors=[]
  const page=await browser.newPage({offline:true,viewport:{width:1152,height:840}})
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if(!r.url().startsWith('file:'))errors.push(r.url())})
  await page.goto(pathToFileURL(html).href)
  assert.equal(await page.locator('#matrix button').count(),32)
  const snapshots=await page.evaluate(()=>{
   const records=[]
   for(let d=7;d<=71;d++){
    by('slider').value=String(d)
    by('slider').dispatchEvent(new Event('input'))
    if(Number(by('depth').value)!==d)throw Error('Slider display')
    const score=['overall','precision','recall'].map(x=>by(x).textContent)
    const values=tiles.map(t=>{
     t.click()
     return [by('fraction').textContent,by('ratio').textContent,by('bits').textContent,
             Array.from(document.querySelectorAll('#rows strong'),z=>z.textContent)]
    })
    records.push({score,values})
   }
   return records
  })
  for(let d=7;d<=71;d++){
   const cells=calculate(d)
   const {score,values}=snapshots[d-7]
   const sum=cells.reduce((x,y)=>x+y)
   let inside=0n
   for(let z=0;z<32;z++){
    const parts=[0,32,64,96].map(k=>cells[k+z])
    const total=parts.reduce((x,y)=>x+y)
    if(z===14||z===27)inside+=total
    assert.deepEqual(values[z],[reduce(total,4n*denom),expectShare(total,4n*denom,6),
      z.toString(2).padStart(5,'0'),parts.map(x=>expectShare(x,denom,3))],d+' / '+z)
   }
   assert.deepEqual(score,[expectShare(sum,128n*denom,3),expectShare(inside,8n*denom,2),expectShare(inside,sum,2)])
   assert.equal(reduce(sum,128n*denom).replaceAll(' ',''),table.levels[d-6][2])
  }
  await page.locator('.tile').nth(14).click()
  await page.locator('[data-depth="7"]').click()
  assert.equal(await page.locator('#fraction').textContent(),'3 / 4')
  await page.locator('[data-depth="71"]').click()
  await page.locator('.tile').nth(27).click()
  assert.equal(await page.locator('#fraction').textContent(),'15 / 16')
  await page.locator('.tile').nth(14).click()
  const widths=[320,360,375,390,412,568,760,768,914,980,1152,1366]
  for(const width of widths){
   await page.setViewportSize({width,height:840})
   const overflow=await page.evaluate(()=>{
    const errors=[]
    for(const d of [7,71]){
     by('slider').value=String(d)
     draw()
     document.querySelector('details').open=true
     for(const z of [0,14,27,29,7,1,31]){
      tiles[z].click()
      for(const elm of document.querySelectorAll('body,main,aside,.line,.numbers,.tile,.score,#fraction,p,footer')){
       if(elm.scrollWidth>elm.clientWidth+1)errors.push([elm.id||elm.className||elm.tagName,d,z,elm.scrollWidth-elm.clientWidth])
      }
     }
    }
    document.querySelector('details').open=false
    tiles[14].click()
    return errors
   })
   assert.deepEqual(overflow,[],width+'px '+JSON.stringify(overflow.slice(0,5)))
   if(process.argv[2]&&[390,1152].includes(width)){
    const shot=await page.screenshot({fullPage:true})
    fs.writeFileSync(path.join(process.argv[2],width+'.png'),shot,{flag:'wx'})
   }
  }
  assert.deepEqual(errors,[])
  console.log('PASS 65 depths, 2080 exact shares, 8320 extension percentages, 195 headline values, 12 viewport widths, offline.')
  for(const file of [html,source,__filename]){
   console.log(path.basename(file),createHash('sha256').update(fs.readFileSync(file)).digest('hex'))
  }
 }finally{await browser.close()}
}
run().catch(e=>{console.error(e);process.exitCode=1})
